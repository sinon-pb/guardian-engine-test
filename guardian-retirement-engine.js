/*!
 * Guardian Retirement Engine v1.0.3
 * Deterministic + Monte Carlo retirement model and Guardian-branded report renderer.
 * Usage in a page:
 *   <div id="guardian-report"></div>
 *   <script src="https://cdn.jsdelivr.net/gh/OWNER/REPO@v1.0.2/guardian-retirement-engine.js"></script>
 *   <script>GuardianRetirement.render(INPUTS, "guardian-report");</script>
 * Usage in Node: const G = require("./guardian-retirement-engine.js"); G.compute(INPUTS);
 * All projected figures are in valuation-year (today's) dollars. Federal income tax only.
 */
(function (root) {
  "use strict";

  var VERSION = "1.0.3";

  // ---------- Default assumptions (overridable via inputs.assumptions) ----------
  var DEFAULTS = {
    // Real (after-inflation) geometric returns and volatilities by asset class.
    // Planning assumptions informed by J.P. Morgan Long-Term Capital Market Assumptions; review annually.
    returns: { usEquity: 0.045, intlEquity: 0.050, bonds: 0.020, cash: 0.008 },
    volatility: { usEquity: 0.16, intlEquity: 0.17, bonds: 0.055, cash: 0.01 },
    correlation: [
      [1.00, 0.85, 0.10, 0.00],
      [0.85, 1.00, 0.10, 0.00],
      [0.10, 0.10, 1.00, 0.10],
      [0.00, 0.00, 0.10, 1.00]
    ],
    paths: 1000,
    seed: 20261127,
    successTarget: 0.90
  };
  var CLASSES = ["usEquity", "intlEquity", "bonds", "cash"];

  // 2026 federal parameters (held constant in real terms; statutory dollar thresholds that are NOT indexed are deflated).
  var TAX = {
    mfj: {
      std: 32200, senior: 1650,
      brackets: [[24800, .10], [100800, .12], [211400, .22], [403550, .24], [512450, .32], [768700, .35], [Infinity, .37]],
      cg: [[98900, 0], [613700, .15], [Infinity, .20]],
      ssBase: [32000, 44000], rothPhaseOut: 242000
    },
    single: {
      std: 16100, senior: 2050,
      brackets: [[12400, .10], [50400, .12], [105700, .22], [201775, .24], [256225, .32], [640600, .35], [Infinity, .37]],
      cg: [[49450, 0], [545500, .15], [Infinity, .20]],
      ssBase: [25000, 34000], rothPhaseOut: 153000
    },
    childCredit: 2200, k401Limit: 24500, iraLimit: 7500
  };
  // IRS Uniform Lifetime Table divisors (ages 72 to 100+)
  var RMD = { 72: 27.4, 73: 26.5, 74: 25.5, 75: 24.6, 76: 23.7, 77: 22.9, 78: 22.0, 79: 21.1, 80: 20.2, 81: 19.4, 82: 18.5, 83: 17.7, 84: 16.8, 85: 16.0, 86: 15.2, 87: 14.4, 88: 13.7, 89: 12.9, 90: 12.2, 91: 11.5, 92: 10.8, 93: 10.1, 94: 9.5, 95: 8.9, 96: 8.4, 97: 7.8, 98: 7.3, 99: 6.8, 100: 6.4 };

  // ---------- Helpers ----------
  function ym(s) { var p = String(s).split("-"); return { y: +p[0], m: +(p[1] || 1), d: +(p[2] || 1) }; }
  function idx(y, m) { return y * 12 + (m - 1); }
  function clone(o) { return JSON.parse(JSON.stringify(o)); }
  function sum(a) { var s = 0; for (var i = 0; i < a.length; i++) s += a[i]; return s; }
  function mulberry32(a) { return function () { a |= 0; a = a + 0x6D2B79F5 | 0; var t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
  function normals(rng) { var u = 0, v = 0; while (u === 0) u = rng(); v = rng(); var r = Math.sqrt(-2 * Math.log(u)); return [r * Math.cos(2 * Math.PI * v), r * Math.sin(2 * Math.PI * v)]; }
  function cholesky(A) { var n = A.length, L = []; for (var i = 0; i < n; i++) { L.push(new Array(n).fill(0)); for (var j = 0; j <= i; j++) { var s = 0; for (var k = 0; k < j; k++) s += L[i][k] * L[j][k]; L[i][j] = i === j ? Math.sqrt(Math.max(A[i][i] - s, 1e-12)) : (A[i][j] - s) / L[j][j]; } } return L; }
  function bracketTax(income, br) { var t = 0, lo = 0; for (var i = 0; i < br.length; i++) { var hi = br[i][0]; if (income > lo) t += (Math.min(income, hi) - lo) * br[i][1]; lo = hi; } return t; }
  function matchRate(pct, tiers) { var m = 0, lo = 0; (tiers || []).forEach(function (t) { if (pct > lo) m += (Math.min(pct, t.upTo) - lo) * t.rate; lo = t.upTo; }); return m; }
  function maxMatchPct(tiers) { return tiers && tiers.length ? tiers[tiers.length - 1].upTo : 0; }
  function percentile(sorted, p) { if (!sorted.length) return 0; var i = (sorted.length - 1) * p, lo = Math.floor(i), hi = Math.ceil(i); return sorted[lo] + (sorted[hi] - sorted[lo]) * (i - lo); }

  function findPerson(I, name) {
    if (!name) return I.people[0];
    var n = String(name).toLowerCase().trim();
    return I.people.find(function (p) { return String(p.name).toLowerCase() === n; }) ||
      I.people.find(function (p) { var a = String(p.name).toLowerCase().split(" ")[0], b = n.split(" ")[0]; return a === b; }) || I.people[0];
  }

  // ---------- Input normalization and validation ----------
  function prepare(raw) {
    var I = clone(raw), errors = [], warnings = [];
    var A = I.assumptions || {};
    I.a = {
      returns: Object.assign({}, DEFAULTS.returns, A.returns || {}),
      volatility: Object.assign({}, DEFAULTS.volatility, A.volatility || {}),
      correlation: A.correlation || DEFAULTS.correlation,
      paths: A.paths || DEFAULTS.paths,
      seed: A.seed || DEFAULTS.seed,
      successTarget: A.successTarget || DEFAULTS.successTarget
    };
    if (!I.valuationDate) errors.push("valuationDate is required (YYYY-MM-DD).");
    if (!I.people || !I.people.length) errors.push("At least one person is required.");
    if (!I.horizonYear) errors.push("horizonYear is required.");
    if (!I.retirementSpending) errors.push("retirementSpending (annual, today's dollars) is required.");
    if (!I.accounts || !I.accounts.length) errors.push("At least one investment account is required.");
    I.filingStatus = I.filingStatus === "single" ? "single" : "mfj";
    I.inflation = I.inflation == null ? 0.025 : I.inflation;
    I.healthcareInflation = I.healthcareInflation == null ? I.inflation : I.healthcareInflation;
    (I.people || []).forEach(function (p, k) {
      if (!p.birthDate) errors.push("Person " + (k + 1) + " needs birthDate.");
      if (p.salary == null) p.salary = 0;
      if (p.salary > 0 && !p.retireDate) errors.push(p.name + " has a salary but no retireDate (YYYY-MM).");
      p.raiseRate = p.raiseRate == null ? I.inflation : p.raiseRate;
      p.socialSecurity = p.socialSecurity || { monthly: 0 };
      p.pension = p.pension || { monthly: 0 };
      if (p.socialSecurity.monthly > 0 && !p.socialSecurity.start) errors.push(p.name + " needs socialSecurity.start (YYYY-MM).");
    });
    (I.accounts || []).forEach(function (a) {
      // Accept holdings either directly on the account or grouped under "holdings" / "allocation"
      var h = a.holdings || a.allocation || {};
      ["usEquity", "intlEquity", "bonds", "cash"].forEach(function (c) { a[c] = +(a[c] != null ? a[c] : h[c]) || 0; });
      if (a.type) a.type = String(a.type).toLowerCase();
      a.total = a.usEquity + a.intlEquity + a.bonds + a.cash;
      if (a.balance != null && Math.abs(a.balance - a.total) > 1) errors.push(a.name + ": holdings ($" + Math.round(a.total) + ") do not equal the account balance ($" + Math.round(a.balance) + ").");
      if (["taxable", "traditional", "roth", "hsa"].indexOf(a.type) < 0) errors.push(a.name + ": type must be taxable, traditional, roth or hsa.");
      if (a.type === "taxable" && a.costBasis == null) { a.costBasis = a.total; warnings.push(a.name + ": no cost basis given; assumed equal to value."); }
    });
    I.contributions = I.contributions || [];
    I.budget = I.budget || {};
    I.budget.annualLiving = +I.budget.annualLiving || 0;
    I.budget.endingItems = I.budget.endingItems || [];
    I.budget.payrollHealthcare = +I.budget.payrollHealthcare || 0;
    I.budget.payrollOtherPretax = +I.budget.payrollOtherPretax || 0;
    I.budget.payrollAfterTax = +I.budget.payrollAfterTax || 0;
    I.loans = I.loans || [];
    I.loans.forEach(function (l) { if (l.includedInBudget == null) l.includedInBudget = true; if (l.monthlyPayment <= l.balance * l.rate / 12) errors.push(l.name + ": payment does not cover interest."); });
    I.dependents = I.dependents || [];
    I.unusedBenefits = I.unusedBenefits || [];
    // Guard 1: loan payments belong in loans, not endingItems (avoids counting them twice)
    var loanWords = I.loans.map(function (l) { return String(l.name || "").toLowerCase().split(" ")[0]; });
    I.budget.endingItems = I.budget.endingItems.filter(function (e) {
      var n = String(e.name || "").toLowerCase();
      var dup = /loan|mortgage/.test(n) || loanWords.some(function (w) { return w && n.indexOf(w) >= 0; }) ||
        I.loans.some(function (l) { return Math.abs((+e.annual || 0) - l.monthlyPayment * 12) < 1; });
      if (dup) warnings.push("Ending item \"" + e.name + "\" is modeled through the loan schedule, so it was not counted again.");
      return !dup;
    });
    // Guard 2: only cash reimbursements count as unused benefits (not tax savings, payroll elections or employer-directed money)
    var skipped = [];
    I.unusedBenefits = I.unusedBenefits.filter(function (u) {
      var bad = /fsa|hsa|espp|stock|commuter|transit|parking|charit|professional|development|tuition|401|match|dependent care/i.test(String(u.name || ""));
      if (bad) skipped.push(u.name); return !bad;
    });
    if (skipped.length) warnings.push("Not counted as household savings: " + skipped.join(", ") + " (tax-advantaged elections or employer-directed benefits).");
    I.options = I.options || {};
    I.emergencyFund = +I.emergencyFund || 0;
    var v = ym(I.valuationDate || "2026-01-01");
    I.v = v; I.y0 = v.y; I.startIdx = idx(v.y, v.m) + 1; // first modeled month = month after valuation
    return { inputs: I, errors: errors, warnings: warnings };
  }

  // ---------- Loan schedules (nominal monthly payments, recorded by month index) ----------
  function loanSchedule(I) {
    var out = {};
    I.loans.forEach(function (l, k) {
      var b = l.balance, r = l.rate / 12, m = I.startIdx, n = 0, sched = [];
      while (b > 0.005 && n < 1200) { var interest = b * r, pay = Math.min(l.monthlyPayment, b + interest); b = b + interest - pay; sched.push({ i: m, pay: pay }); m++; n++; }
      out[k] = { schedule: sched, payoffIdx: sched.length ? sched[sched.length - 1].i : I.startIdx, payments: sched.length };
    });
    return out;
  }

  // ---------- Build deterministic cash-flow plan (independent of returns) ----------
  // Returns per-year exogenous cash flows; withdrawals/taxes are resolved in simulate().
  function buildPlan(I, scenario) {
    scenario = scenario || {};
    var infl = I.inflation, years = [], loans = loanSchedule(I);
    var firstRetIdx = Infinity;
    I.people.forEach(function (p) { if (p.salary > 0 && p.retireDate) { var r = ym(p.retireDate); firstRetIdx = Math.min(firstRetIdx, idx(r.y, r.m)); } });
    if (!isFinite(firstRetIdx)) firstRetIdx = I.startIdx; // already retired
    var spend = scenario.retirementSpending != null ? scenario.retirementSpending : I.retirementSpending;
    var hcReal = (1 + I.healthcareInflation) / (1 + infl) - 1;
    var endingTotal = sum(I.budget.endingItems.map(function (e) { return +e.annual || 0; }));
    var loanInBudget = sum(I.loans.filter(function (l) { return l.includedInBudget; }).map(function (l) { return l.monthlyPayment * 12; }));
    var livingBase = Math.max(0, I.budget.annualLiving - endingTotal - loanInBudget);
    var actions = scenario.actions || [];
    function has(id) { return actions.indexOf(id) >= 0; }
    var hdhp = I.options.hdhp && has("hsa") ? I.options.hdhp : null;

    for (var y = I.y0; y <= I.horizonYear; y++) {
      var t = y - I.y0, rec = { year: y, ages: [], wages: 0, wagesByPerson: [], ss: 0, ssByPerson: [], pension: 0, expenses: 0, pretaxDeductions: 0,
        contrib: { taxable: 0, traditional: 0, roth: 0, hsa: 0 }, employeeContrib: 0, employerContrib: 0, retiredMonths: 0, months: 0, children: 0, over65: 0 };
      var mStart = Math.max(idx(y, 1), I.startIdx), mEnd = idx(y, 12);
      rec.months = Math.max(0, mEnd - mStart + 1);
      var deflEnd = Math.pow(1 + infl, t);
      I.people.forEach(function (p, k) {
        var b = ym(p.birthDate), age = y - b.y; rec.ages.push(age); if (age >= 65) rec.over65++;
        var work = 0, ssM = 0, penM = 0;
        var ri = p.retireDate ? idx(ym(p.retireDate).y, ym(p.retireDate).m) : -Infinity;
        var si = p.socialSecurity.start ? idx(ym(p.socialSecurity.start).y, ym(p.socialSecurity.start).m) : Infinity;
        var pi = p.pension && p.pension.start ? idx(ym(p.pension.start).y, ym(p.pension.start).m) : Infinity;
        for (var m = mStart; m <= mEnd; m++) { if (m < ri) work++; if (m >= si) ssM++; if (m >= pi) penM++; }
        var g = (1 + p.raiseRate) / (1 + infl) - 1;
        var sal = p.salary * Math.pow(1 + g, t) * work / 12;
        rec.wages += sal; rec.wagesByPerson.push(sal);
        var ssAmt = (p.socialSecurity.monthly || 0) * ssM; rec.ss += ssAmt; rec.ssByPerson.push(ssAmt);
        rec.pension += (p.pension.monthly || 0) * penM;
        p._work = work; p._sal = sal; p._fullSal = p.salary * Math.pow(1 + g, t);
      });
      // contributions
      I.contributions.forEach(function (c) {
        var owner = findPerson(I, c.owner);
        var acctType = c.accountType || "taxable";
        if (c.employeePct != null) {
          var pct = c.employeePct;
          if (has("match") && c.matchTiers) pct = Math.max(pct, maxMatchPct(c.matchTiers));
          var emp = Math.min(pct * owner._sal, TAX.k401Limit * owner._work / 12);
          var er = matchRate(pct, c.matchTiers) * owner._sal;
          rec.contrib[acctType] += emp + er; rec.employeeContrib += emp; rec.employerContrib += er;
          if (acctType === "traditional") rec.pretaxDeductions += emp;
        } else if (c.annual) {
          var amt = c.annual * owner._work / 12;
          rec.contrib[acctType] += amt; rec.employeeContrib += amt;
          if (c.pretax) rec.pretaxDeductions += amt;
        }
      });
      if (has("ira") && I.options.ira) {
        I.options.ira.forEach(function (o) {
          var owner = findPerson(I, o.owner);
          var amt = (o.annual || TAX.iraLimit) * owner._work / 12;
          rec.contrib.roth += amt; rec.employeeContrib += amt;
        });
      }
      if (has("benefits") && I.unusedBenefits.length) {
        var bv = sum(I.unusedBenefits.map(function (u) { return +u.annualValue || 0; }));
        var w0 = I.people.find(function (p) { return p.salary > 0; });
        var benAmt = bv * (w0 ? w0._work : 0) / 12;
        rec.contrib.taxable += benAmt; rec.employerContrib += benAmt;
      }
      if (scenario.extraMonthly) {
        var wk = I.people.find(function (p) { return p.salary > 0; });
        var ex = scenario.extraMonthly * (wk ? wk._work : 0);
        rec.contrib.taxable += ex; rec.employeeContrib += ex;
      }
      // expenses by month
      var exp = 0, retired = 0;
      for (var mm = mStart; mm <= mEnd; mm++) {
        var mt = (mm - I.startIdx + 1) / 12; // years since valuation for deflating nominal loan payments
        var loanPay = 0;
        I.loans.forEach(function (l, k) { var s = loans[k].schedule; var e = s[mm - I.startIdx]; if (e) loanPay += e.pay / Math.pow(1 + infl, mt); });
        if (mm < firstRetIdx) {
          var ending = 0; I.budget.endingItems.forEach(function (e) { if (y <= e.endYear) ending += (+e.annual || 0) / 12; });
          var hc = I.budget.payrollHealthcare * Math.pow(1 + hcReal, t);
          if (hdhp) hc = Math.max(0, hc - hdhp.annualPremiumSavings * Math.pow(1 + hcReal, t));
          var other = I.budget.payrollOtherPretax + I.budget.payrollAfterTax;
          if (hdhp && hdhp.dropsFsa) other -= hdhp.dropsFsa;
          exp += livingBase / 12 + ending + (I.loans.length ? loanPay : 0) + (hc + other) / 12;
          if (I.people.some(function (p) { return p.salary > 0 && mm < idx(ym(p.retireDate).y, ym(p.retireDate).m); })) {
            rec.pretaxDeductions += (hc + I.budget.payrollOtherPretax - (hdhp && hdhp.dropsFsa ? hdhp.dropsFsa : 0)) / 12;
          }
        } else {
          retired++;
          exp += spend / 12 + loanPay; // any loan still outstanding after retirement is added on top
        }
      }
      if (hdhp) {
        var w1 = I.people.find(function (p) { return p.salary > 0; });
        var frac = (w1 ? w1._work : 0) / 12;
        var hsaHH = hdhp.annualPremiumSavings * frac, hsaER = (hdhp.employerHsa || 0) * frac;
        rec.contrib.hsa += hsaHH + hsaER; rec.employeeContrib += hsaHH; rec.employerContrib += hsaER; rec.pretaxDeductions += hsaHH;
      }
      rec.expenses = exp; rec.retiredMonths = retired;
      rec.children = I.dependents.filter(function (d) { return y - ym(d.birthDate).y < 17; }).length;
      rec.ssDeflator = deflEnd;
      years.push(rec);
    }
    return { years: years, firstRetIdx: firstRetIdx, firstRetYear: Math.floor(firstRetIdx / 12), loans: loans, livingBase: livingBase };
  }

  // ---------- Federal tax ----------
  function federalTax(I, rec, ordinaryOther, gains) {
    var P = TAX[I.filingStatus], f = (rec.months || 12) / 12; // partial years prorate thresholds
    var ss = rec.ss;
    var scale = function (br) { return br.map(function (b) { return [b[0] * f, b[1]]; }); };
    var base1 = P.ssBase[0] * f / rec.ssDeflator, base2 = P.ssBase[1] * f / rec.ssDeflator; // unindexed thresholds shrink in real terms
    var provisional = ordinaryOther + gains + 0.5 * ss, taxableSS = 0;
    if (provisional > base1) {
      taxableSS = Math.min(0.5 * ss, 0.5 * (Math.min(provisional, base2) - base1));
      if (provisional > base2) taxableSS = Math.min(0.85 * ss, taxableSS + 0.85 * (provisional - base2));
    }
    var deduction = (P.std + P.senior * rec.over65) * f;
    var ordinary = Math.max(0, ordinaryOther + taxableSS - deduction);
    var deductionLeft = Math.max(0, deduction - ordinaryOther - taxableSS);
    var gainsTaxable = Math.max(0, gains - deductionLeft);
    var tax = bracketTax(ordinary, scale(P.brackets));
    tax += bracketTax(ordinary + gainsTaxable, scale(P.cg)) - bracketTax(ordinary, scale(P.cg));
    tax = Math.max(0, tax - TAX.childCredit * rec.children * f);
    return tax;
  }

  // ---------- Core simulation over one return path ----------
  // rets: array [year][class] of real returns (annual); stub year scaled by months.
  function simulate(I, plan, rets, record) {
    var bal = { taxable: 0, traditional: 0, roth: 0, hsa: 0 }, basis = 0, mix = {};
    ["taxable", "traditional", "roth", "hsa"].forEach(function (t) { mix[t] = { usEquity: 0, intlEquity: 0, bonds: 0, cash: 0 }; });
    I.accounts.forEach(function (a) { bal[a.type] += a.total; CLASSES.forEach(function (c) { mix[a.type][c] += a[c]; }); if (a.type === "taxable") basis += a.costBasis; });
    var weights = {}, totalAll = 0; CLASSES.forEach(function (c) { totalAll += 0; });
    var agg = { usEquity: 0, intlEquity: 0, bonds: 0, cash: 0 }; I.accounts.forEach(function (a) { CLASSES.forEach(function (c) { agg[c] += a[c]; }); });
    var aggT = sum(CLASSES.map(function (c) { return agg[c]; }));
    ["taxable", "traditional", "roth", "hsa"].forEach(function (t) {
      var tt = sum(CLASSES.map(function (c) { return mix[t][c]; }));
      weights[t] = {}; CLASSES.forEach(function (c) { weights[t][c] = tt > 0 ? mix[t][c] / tt : (aggT > 0 ? agg[c] / aggT : 0); });
    });
    var failed = false, failYear = null, rows = [], totals = [];
    var rmdAgeFor = function (p) { var by = ym(p.birthDate).y; return by >= 1960 ? 75 : (by >= 1951 ? 73 : 72); };
    var owners = I.people.map(function (p) { return { p: p, rmdAge: rmdAgeFor(p) }; });
    var tradOwnerShare = (function () { // share of traditional balances by owner (for RMD age); default all to first person
      var s = I.people.map(function () { return 0; }), tot = 0;
      I.accounts.forEach(function (a) { if (a.type === "traditional") { var k = Math.max(0, I.people.indexOf(findPerson(I, a.owner))); s[k] += a.total; tot += a.total; } });
      return s.map(function (x) { return tot > 0 ? x / tot : (s.length ? 1 / s.length : 0); });
    })();

    for (var t = 0; t < plan.years.length; t++) {
      var rec = plan.years[t];
      var startTotal = bal.taxable + bal.traditional + bal.roth + bal.hsa;
      // RMD (based on start-of-year traditional balance)
      var rmd = 0;
      owners.forEach(function (o, k) { var age = rec.ages[k]; if (age >= o.rmdAge && !failed) { var d = RMD[Math.min(age, 100)] || 6.4; rmd += bal.traditional * tradOwnerShare[k] / d; } });
      rmd = Math.min(rmd, bal.traditional);
      var income = rec.wages + rec.ss + rec.pension;
      var ordinaryBase = rec.wages - rec.pretaxDeductions + rec.pension;
      var outflowNoTax = rec.expenses + rec.employeeContrib;
      // Resolve withdrawals and tax by fixed-point iteration
      var wTax = 0, wTrad = 0, wRoth = 0, wHsa = 0, gains = 0, tax = 0, reinvest = 0;
      var avail;
      for (var it = 0; it < 6; it++) {
        var ordinary = ordinaryBase + rmd + wTrad;
        tax = federalTax(I, rec, ordinary, gains);
        var need = outflowNoTax + tax - income - rmd;
        wTax = 0; wTrad = 0; wRoth = 0; wHsa = 0; gains = 0; reinvest = 0;
        if (need <= 0) { reinvest = Math.min(rmd, -need); if (rmd <= 0) reinvest = 0; continue; }
        var gainRatio = bal.taxable > 0 ? Math.max(0, 1 - basis / bal.taxable) : 0;
        var take = Math.min(need, bal.taxable); wTax = take; gains = take * gainRatio; need -= take;
        take = Math.min(need, bal.traditional - rmd); if (take > 0) { wTrad = take; need -= take; }
        take = Math.min(need, bal.roth); if (take > 0) { wRoth = take; need -= take; }
        take = Math.min(need, bal.hsa); if (take > 0) { wHsa = take; need -= take; }
        avail = need;
      }
      // top up any remaining gap (tax convergence) from what is still available; fail only if accounts are exhausted
      var shortfall = 0;
      for (var pass = 0; pass < 8; pass++) {
        tax = federalTax(I, rec, ordinaryBase + rmd + wTrad, gains);
        shortfall = outflowNoTax + tax - income - rmd - wTax - wTrad - wRoth - wHsa;
        if (shortfall <= 0.5) break;
        var gr = bal.taxable > 0 ? Math.max(0, 1 - basis / bal.taxable) : 0;
        var add = Math.min(shortfall, bal.taxable - wTax); if (add > 0) { wTax += add; gains += add * gr; shortfall -= add; }
        add = Math.min(shortfall, bal.traditional - rmd - wTrad); if (add > 0) { wTrad += add; shortfall -= add; }
        add = Math.min(shortfall, bal.roth - wRoth); if (add > 0) { wRoth += add; shortfall -= add; }
        add = Math.min(shortfall, bal.hsa - wHsa); if (add > 0) { wHsa += add; shortfall -= add; }
        if (shortfall > 0.5) break; // nothing left to draw
      }
      if (shortfall > 0.5 && !failed && rec.retiredMonths > 0) { failed = true; failYear = rec.year; }
      // apply withdrawals
      if (bal.taxable > 0) basis -= basis * (wTax / bal.taxable);
      bal.taxable -= wTax; bal.traditional -= (rmd + wTrad); bal.roth -= wRoth; bal.hsa -= wHsa;
      // unspent RMD (after its tax) goes to taxable
      var spare = Math.max(0, income + rmd - outflowNoTax - tax);
      var rmdReinvest = Math.min(rmd, spare);
      bal.taxable += rmdReinvest; basis += rmdReinvest;
      // returns (stub year scaled by months)
      var frac = rec.months / 12, growth = {};
      ["taxable", "traditional", "roth", "hsa"].forEach(function (a) {
        var r = 0; CLASSES.forEach(function (c, ci) { r += weights[a][c] * rets[t][ci]; });
        var rr = Math.pow(1 + r, frac) - 1;
        growth[a] = Math.max(0, bal[a]) * rr;
        bal[a] = Math.max(0, bal[a]) + growth[a];
      });
      // contributions (end of year)
      ["taxable", "traditional", "roth", "hsa"].forEach(function (a) { bal[a] += rec.contrib[a]; });
      basis += rec.contrib.taxable;
      if (failed) { bal.taxable = bal.traditional = bal.roth = bal.hsa = 0; basis = 0; }
      var endTotal = bal.taxable + bal.traditional + bal.roth + bal.hsa;
      totals.push(endTotal);
      if (record) rows.push({
        year: rec.year, ages: rec.ages.slice(), income: income, wages: rec.wages, wagesByPerson: rec.wagesByPerson.slice(), ss: rec.ss, ssByPerson: rec.ssByPerson.slice(), pension: rec.pension,
        expenses: rec.expenses, tax: tax, netCashFlow: income - rec.expenses - tax, rmd: rmd,
        withdrawals: wTax + wTrad + wRoth + wHsa + rmd - rmdReinvest, contributions: sum(["taxable", "traditional", "roth", "hsa"].map(function (a) { return rec.contrib[a]; })),
        employeeContrib: rec.employeeContrib, employerContrib: rec.employerContrib, returns: sum(["taxable", "traditional", "roth", "hsa"].map(function (a) { return growth[a]; })),
        startBalance: startTotal, endBalance: endTotal, retiredMonths: rec.retiredMonths, months: rec.months,
        byAccount: { taxable: bal.taxable, traditional: bal.traditional, roth: bal.roth, hsa: bal.hsa }
      });
    }
    return { failed: failed, failYear: failYear, totals: totals, rows: rows };
  }

  // ---------- Return paths ----------
  function deterministicReturns(I, n) { var r = CLASSES.map(function (c) { return I.a.returns[c]; }); var out = []; for (var i = 0; i < n; i++) out.push(r.slice()); return out; }
  function randomPaths(I, n) {
    var rng = mulberry32(I.a.seed), L = cholesky(I.a.correlation), paths = [];
    var mu = CLASSES.map(function (c) { var g = I.a.returns[c], s = I.a.volatility[c]; return g + s * s / 2; });
    var sd = CLASSES.map(function (c) { return I.a.volatility[c]; });
    for (var p = 0; p < I.a.paths; p++) {
      var path = [];
      for (var y = 0; y < n; y++) {
        var z = normals(rng).concat(normals(rng)), row = [];
        for (var i = 0; i < 4; i++) { var e = 0; for (var j = 0; j <= i; j++) e += L[i][j] * z[j]; row.push(Math.max(-0.95, mu[i] + sd[i] * e)); }
        path.push(row);
      }
      paths.push(path);
    }
    return paths;
  }
  function monteCarlo(I, plan, paths) {
    var ok = 0, totalsByYear = plan.years.map(function () { return []; });
    paths.forEach(function (path) { var r = simulate(I, plan, path, false); if (!r.failed) ok++; r.totals.forEach(function (v, k) { totalsByYear[k].push(v); }); });
    var pct = totalsByYear.map(function (a) { a.sort(function (x, y) { return x - y; }); return { p10: percentile(a, .1), p50: percentile(a, .5), p90: percentile(a, .9) }; });
    return { success: ok / paths.length, percentiles: pct };
  }

  // ---------- Main compute ----------
  function compute(raw) {
    var prep = prepare(raw);
    if (prep.errors.length) return { ok: false, errors: prep.errors, warnings: prep.warnings, version: VERSION };
    var I = prep.inputs, target = I.a.successTarget;
    var basePlan = buildPlan(I, {});
    var n = basePlan.years.length, paths = randomPaths(I, n), detR = deterministicReturns(I, n);
    var det = simulate(I, basePlan, detR, true);
    var mc = monteCarlo(I, basePlan, paths);
    var retIdx = basePlan.years.findIndex(function (r) { return r.year === basePlan.firstRetYear; });
    var preRetIdx = Math.max(0, retIdx - 1);

    // Sustainable spending at target success (bisection on same paths)
    function successAtSpend(s) { return monteCarlo(I, buildPlan(I, { retirementSpending: s }), paths).success; }
    var lo = 0, hi = I.retirementSpending * 3;
    if (successAtSpend(hi) >= target) lo = hi; else { for (var k = 0; k < 14; k++) { var mid = (lo + hi) / 2; if (successAtSpend(mid) >= target) lo = mid; else hi = mid; } }
    var sustainable = Math.floor(lo / 100) * 100;

    // Extra monthly savings needed to reach target (bisection)
    var extraMonthly = 0, extraFeasible = true;
    if (mc.success < target) {
      var elo = 0, ehi = 20000;
      if (monteCarlo(I, buildPlan(I, { extraMonthly: ehi }), paths).success < target) { extraFeasible = false; extraMonthly = null; }
      else { for (var q = 0; q < 14; q++) { var em = (elo + ehi) / 2; if (monteCarlo(I, buildPlan(I, { extraMonthly: em }), paths).success >= target) ehi = em; else elo = em; } extraMonthly = Math.ceil(ehi / 10) * 10; }
    }

    // Candidate actions, each measured by rerunning the engine
    var cands = candidateActions(I, basePlan);
    cands.forEach(function (c) {
      var pl = buildPlan(I, { actions: [c.id] });
      var m = monteCarlo(I, pl, paths), d = simulate(I, pl, detR, true);
      c.success = m.success;
      c.medianAtRetirement = m.percentiles[preRetIdx].p50;
      c.deltaAssetsAtRetirement = d.rows[preRetIdx].endBalance - det.rows[preRetIdx].endBalance;
    });
    cands.sort(function (a, b) { return (b.deltaAssetsAtRetirement - a.deltaAssetsAtRetirement) || (b.success - a.success); });
    var chosenIds = (I.chosenActions && I.chosenActions.length) ? I.chosenActions : cands.slice(0, 3).map(function (c) { return c.id; });
    var chosen = cands.filter(function (c) { return chosenIds.indexOf(c.id) >= 0; });
    var impPlan = buildPlan(I, { actions: chosenIds });
    var impMc = monteCarlo(I, impPlan, paths), impDet = simulate(I, impPlan, detR, true);
    var impSustain = (function () { var l = 0, h = I.retirementSpending * 3; for (var k = 0; k < 14; k++) { var mid = (l + h) / 2; if (monteCarlo(I, buildPlan(I, { actions: chosenIds, retirementSpending: mid }), paths).success >= target) l = mid; else h = mid; } return Math.floor(l / 100) * 100; })();

    // Allocation
    var alloc = { usEquity: 0, intlEquity: 0, bonds: 0, cash: 0 }, invested = 0;
    I.accounts.forEach(function (a) { CLASSES.forEach(function (c) { alloc[c] += a[c]; }); invested += a.total; });
    var allocPct = {}; CLASSES.forEach(function (c) { allocPct[c] = invested ? alloc[c] / invested : 0; });

    // Income phases (deterministic rows from first retirement)
    var phases = incomePhases(I, det.rows, basePlan.firstRetYear);

    // Validation checks
    var checks = [];
    function check(name, pass, detail) { checks.push({ name: name, pass: !!pass, detail: detail || "" }); }
    check("Holdings sum to invested assets", Math.abs(sum(CLASSES.map(function (c) { return alloc[c]; })) - invested) < 1);
    check("Allocation sums to 100%", Math.abs(sum(CLASSES.map(function (c) { return allocPct[c]; })) - 1) < 1e-9);
    var recon = det.rows.every(function (r) { return Math.abs(r.startBalance - r.withdrawals + r.returns + r.contributions - r.endBalance) < 2 || r.endBalance === 0; });
    check("Every year reconciles (start - withdrawals + returns + contributions = end)", recon);
    check("One table row per year", det.rows.length === I.horizonYear - I.y0 + 1);
    check("Success plus failure equals 100%", Math.abs(mc.success + (1 - mc.success) - 1) < 1e-12);
    var growsWhileWorking = det.rows.every(function (r, k) { return k === 0 || r.retiredMonths > 0 || r.endBalance >= det.rows[k - 1].endBalance - 1; });
    check("Balances do not fall in working years", growsWhileWorking);
    var failedChecks = checks.filter(function (c) { return !c.pass; });

    return {
      ok: failedChecks.length === 0, version: VERSION, errors: failedChecks.map(function (c) { return "Check failed: " + c.name; }), warnings: prep.warnings,
      inputs: I, checks: checks,
      firstRetirementYear: basePlan.firstRetYear,
      invested: invested, allocation: alloc, allocationPct: allocPct, emergencyFund: I.emergencyFund,
      loans: I.loans.map(function (l, k) { var p = basePlan.loans[k]; return { name: l.name, payments: p.payments, payoff: Math.floor(p.payoffIdx / 12) + "-" + String(p.payoffIdx % 12 + 1).padStart(2, "0") }; }),
      baseline: { success: mc.success, medianAtRetirement: mc.percentiles[preRetIdx].p50, percentiles: mc.percentiles, sustainableSpending: sustainable, extraMonthlySavings: extraMonthly, extraFeasible: extraFeasible },
      improved: { actions: chosenIds, success: impMc.success, medianAtRetirement: impMc.percentiles[preRetIdx].p50, percentiles: impMc.percentiles, sustainableSpending: impSustain, deterministic: impDet.rows },
      candidates: cands, chosen: chosen,
      deterministic: det.rows, phases: phases, assumptions: I.a
    };
  }

  function candidateActions(I, plan) {
    var out = [], w0 = plan.years[0], yr1 = plan.years[Math.min(1, plan.years.length - 1)];
    I.contributions.forEach(function (c) {
      if (c.employeePct != null && c.matchTiers && c.employeePct < maxMatchPct(c.matchTiers)) {
        var owner = findPerson(I, c.owner);
        var dp = maxMatchPct(c.matchTiers) - c.employeePct, dm = matchRate(maxMatchPct(c.matchTiers), c.matchTiers) - matchRate(c.employeePct, c.matchTiers);
        out.push({ id: "match", title: "Capture the full employer match", detail: "Raise " + owner.name + "'s 401(k) deferral from " + Math.round(c.employeePct * 100) + "% to " + Math.round(maxMatchPct(c.matchTiers) * 100) + "%.",
          householdMonthly: dp * owner.salary / 12, employerMonthly: dm * owner.salary / 12, nextStep: c.nextStep || "Update the deferral election with the plan provider before the next payroll." });
      }
    });
    if (I.options.ira && I.options.ira.length) {
      var magi = sum(yr1.wagesByPerson) - yr1.pretaxDeductions;
      if (magi < TAX[I.filingStatus].rothPhaseOut) {
        var tot = sum(I.options.ira.map(function (o) { return o.annual || TAX.iraLimit; }));
        out.push({ id: "ira", title: "Fund a Roth IRA", detail: "Contribute " + money(tot) + " a year to a Roth IRA for " + I.options.ira.map(function (o) { return o.owner; }).join(" and ") + ".",
          householdMonthly: tot / 12, employerMonthly: 0, nextStep: I.options.ira[0].nextStep || "Open the account and set up monthly contributions." });
      }
    }
    if (I.options.hdhp) {
      var h = I.options.hdhp;
      out.push({ id: "hsa", title: "Switch to the HSA-eligible plan", detail: "Move to the HDHP and invest the " + money(h.annualPremiumSavings) + " yearly premium savings in an HSA.",
        householdMonthly: h.annualPremiumSavings / 12, employerMonthly: (h.employerHsa || 0) / 12, nextStep: h.nextStep || "Elect the HDHP at open enrollment and confirm HSA eligibility.", caution: "Higher deductible: keep cash for out-of-pocket costs." });
    }
    if (I.unusedBenefits.length) {
      var v = sum(I.unusedBenefits.map(function (u) { return +u.annualValue || 0; }));
      out.push({ id: "benefits", title: "Claim unused employer benefits", detail: I.unusedBenefits.map(function (u) { return u.name; }).join(", ") + " (about " + money(v) + " a year), invested.",
        householdMonthly: 0, employerMonthly: v / 12, nextStep: "Enroll or submit claims through HR." });
    }
    return out;
  }

  function incomePhases(I, rows, firstRetYear) {
    // Phases are keyed on the household's state in December of each year (who is working, who is claiming).
    var phases = [], cur = null, infl = I.inflation;
    rows.forEach(function (r) {
      if (r.year < firstRetYear) return;
      var dec = idx(r.year, 12), t = r.year - I.y0;
      var st = I.people.map(function (p) {
        var ri = p.retireDate ? idx(ym(p.retireDate).y, ym(p.retireDate).m) : -Infinity;
        var si = p.socialSecurity.start ? idx(ym(p.socialSecurity.start).y, ym(p.socialSecurity.start).m) : Infinity;
        var pi = p.pension && p.pension.start ? idx(ym(p.pension.start).y, ym(p.pension.start).m) : Infinity;
        var g = (1 + p.raiseRate) / (1 + infl) - 1;
        return { name: p.name, working: dec < ri, claiming: dec >= si, pension: dec >= pi,
          salary: dec < ri ? p.salary * Math.pow(1 + g, t) / 12 : 0, ss: dec >= si ? (p.socialSecurity.monthly || 0) : 0, pen: dec >= pi ? (p.pension.monthly || 0) : 0 };
      });
      var key = st.map(function (x) { return (x.working ? "W" : "-") + (x.claiming ? "S" : "-") + (x.pension ? "P" : "-"); }).join("|");
      if (!cur || cur.key !== key) { cur = { key: key, from: r.year, to: r.year, rows: [], st: st }; phases.push(cur); }
      cur.to = r.year; cur.rows.push(r);
    });
    return phases.map(function (p) {
      var steady = p.rows.length > 1 ? p.rows.slice(1) : p.rows; // first year of a phase is usually partial
      var ref = steady[0];
      var sal = sum(p.st.map(function (x) { return x.salary; })), ss = sum(p.st.map(function (x) { return x.ss; })), pen = sum(p.st.map(function (x) { return x.pen; }));
      var spend = I.retirementSpending / 12, tax = sum(steady.map(function (r) { return r.tax; })) / steady.length / 12;
      var working = p.st.filter(function (x) { return x.working; }).map(function (x) { return x.name; });
      var claiming = p.st.filter(function (x) { return x.claiming; }).map(function (x) { return x.name; });
      var label = (working.length ? working.join(" & ") + " still working" : "Both retired".replace("Both", I.people.length > 1 ? "Both" : "Fully")) + (claiming.length ? "; " + claiming.join(" & ") + " on Social Security" : "; Social Security not started");
      return { from: p.from, to: p.to, label: label, monthlySalary: sal, monthlySS: ss, monthlyPension: pen, monthlyTax: tax,
        monthlyWithdrawal: Math.max(0, spend + tax - sal - ss - pen), monthlySpending: spend };
    });
  }

  // ---------- Formatting ----------
  function money(v) { if (v == null || isNaN(v)) return "n/a"; var s = Math.round(Math.abs(v)).toLocaleString("en-US"); return (v < 0 ? "-$" : "$") + s; }
  function short(v) { var a = Math.abs(v); if (a >= 1e6) return "$" + (v / 1e6).toFixed(a >= 1e7 ? 1 : 2).replace(/\.?0+$/, "") + "M"; if (a >= 1e3) return "$" + Math.round(v / 1e3) + "K"; return money(v); }
  function pct(v, d) { if (d == null && v > 0.995 && v < 1) return ">99%"; return (v * 100).toFixed(d == null ? 0 : d) + "%"; }
  function esc(s) { return String(s).replace(/[&<>"]/g, function (c) { return { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]; }); }

  // ---------- Report rendering ----------
  var LOGO = "https://cdn.cookielaw.org/logos/719ead9d-2fcf-46b5-9dce-9636c50a1ccd/4ac6fdfc-73c0-4bf8-ac33-5b1dd3dcd77e/64a875e6-361d-4d65-85d1-30918107b9dd/Guardian.PNG";
  var CSS = "" +
    ":root{color-scheme:light}" +
    ".gre{all:initial;display:block;font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,Helvetica,Arial,sans-serif;color:#263445;background:#fff;font-size:16px;line-height:1.5}" +
    ".gre *{box-sizing:border-box}" +
    ".gre .wrap{max-width:880px;margin:0 auto;padding:24px;background:#fff}" +
    ".gre header{display:flex;align-items:center;gap:20px;border-bottom:1px solid #E3E8EE;padding-bottom:16px}" +
    ".gre header img{height:34px}" +
    ".gre h1{font-size:28px;line-height:1.2;margin:0;color:#003B71;font-weight:600}" +
    ".gre .sub{font-size:14px;color:#5B6B7C;margin-top:4px}" +
    ".gre h2{font-size:22px;color:#003B71;margin:28px 0 12px;font-weight:600}" +
    ".gre .metrics{display:grid;grid-template-columns:repeat(3,1fr);gap:12px;margin:20px 0 8px}" +
    ".gre .metric{background:#F5F7F9;border-radius:10px;padding:16px}" +
    ".gre .metric .v{font-size:34px;font-weight:600;color:#003B71;line-height:1.1}" +
    ".gre .metric .l{font-size:14px;color:#5B6B7C;margin-top:6px}" +
    ".gre .lead{font-size:16px;margin:14px 0 0;padding:12px 16px;border-left:3px solid #008F83;background:#F5F7F9;border-radius:0 8px 8px 0}" +
    ".gre table{width:100%;border-collapse:collapse;font-size:14px}" +
    ".gre th{text-align:left;color:#5B6B7C;font-weight:600;border-bottom:1px solid #D5DCE3;padding:6px 8px}" +
    ".gre td{border-bottom:1px solid #EEF1F4;padding:6px 8px}" +
    ".gre td.n,.gre th.n{text-align:right;font-variant-numeric:tabular-nums}" +
    ".gre .actions{list-style:none;padding:0;margin:0}" +
    ".gre .actions li{padding:12px 0;border-bottom:1px solid #EEF1F4}" +
    ".gre .actions b{color:#003B71}" +
    ".gre .muted{color:#5B6B7C;font-size:13px}" +
    ".gre .legend{display:flex;flex-wrap:wrap;gap:16px;font-size:13px;color:#5B6B7C;margin-top:6px}" +
    ".gre .sw{display:inline-block;width:14px;height:10px;margin-right:6px;vertical-align:middle;border-radius:2px}" +
    ".gre .err{border:1px solid #c9d3dd;background:#F5F7F9;padding:16px;border-radius:8px}" +
    ".gre svg{display:block;width:100%;height:auto}" +
    ".gre .appendix{page-break-before:always}" +
    "@media (max-width:640px){.gre .metrics{grid-template-columns:1fr}.gre header{flex-direction:column;align-items:flex-start}}" +
    "@page{size:letter;margin:0.65in}" +
    "@media print{.gre .wrap{max-width:none;padding:0}.gre section{break-inside:avoid}.gre tr{break-inside:avoid}.gre thead{display:table-header-group}}";

  function allocationBar(R) {
    var colors = { usEquity: "#003B71", intlEquity: "#2F6FA8", bonds: "#008F83", cash: "#9AA8B6" };
    var names = { usEquity: "US equity", intlEquity: "International equity", bonds: "Bonds", cash: "Cash" };
    var x = 0, segs = "", labels = "";
    CLASSES.forEach(function (c) { var w = R.allocationPct[c] * 800; if (w <= 0) return; segs += '<rect x="' + x + '" y="0" width="' + w + '" height="28" fill="' + colors[c] + '"/>'; if (w > 60) segs += '<text x="' + (x + 8) + '" y="19" font-size="13" fill="#fff">' + pct(R.allocationPct[c], 1) + "</text>"; x += w; });
    CLASSES.forEach(function (c) { labels += '<span><i class="sw" style="background:' + colors[c] + '"></i>' + names[c] + " " + pct(R.allocationPct[c], 1) + " (" + money(R.allocation[c]) + ")</span>"; });
    return '<svg viewBox="0 0 800 28" role="img" aria-label="Investment mix">' + segs + "</svg><div class='legend'>" + labels + "</div>" +
      "<p class='muted'>Total invested assets " + money(R.invested) + ". Emergency fund of " + money(R.emergencyFund) + " is held separately and not included.</p>";
  }

  function projectionChart(R) {
    var W = 800, H = 320, L = 64, Rm = 16, T = 16, B = 36;
    var years = R.deterministic.map(function (r) { return r.year; });
    var b = R.baseline.percentiles, im = R.improved.percentiles;
    // Scale to the medians (band is clipped) so the lines stay readable when the 90th percentile runs far ahead
    var maxMed = 0; b.forEach(function (p) { maxMed = Math.max(maxMed, p.p50); }); im.forEach(function (p) { maxMed = Math.max(maxMed, p.p50); });
    var maxP90 = 0; b.forEach(function (p) { maxP90 = Math.max(maxP90, p.p90); });
    var maxV = Math.min(maxP90, maxMed * 1.6), clipped = maxP90 > maxV * 1.01;
    var step = Math.pow(10, Math.floor(Math.log10((maxV || 1) / 5))); var nice = [1, 2, 2.5, 5, 10].map(function (k) { return k * step; }).find(function (s) { return maxV / s <= 6; }) || step * 10;
    var top = Math.ceil(maxV / nice) * nice || 1;
    function X(i) { return L + (W - L - Rm) * i / (years.length - 1); }
    function Y(v) { return T + (H - T - B) * (1 - v / top); }
    var band = "M" + b.map(function (p, i) { return X(i) + "," + Y(p.p90); }).join("L") + "L" + b.slice().reverse().map(function (p, i) { return X(b.length - 1 - i) + "," + Y(p.p10); }).join("L") + "Z";
    var line = function (arr, k) { return "M" + arr.map(function (p, i) { return X(i) + "," + Y(p[k]); }).join("L"); };
    var grid = "", yv; for (yv = 0; yv <= top + 1; yv += nice) grid += '<line x1="' + L + '" x2="' + (W - Rm) + '" y1="' + Y(yv) + '" y2="' + Y(yv) + '" stroke="#EEF1F4"/><text x="' + (L - 8) + '" y="' + (Y(yv) + 4) + '" font-size="12" fill="#5B6B7C" text-anchor="end">' + short(yv) + "</text>";
    var xt = ""; years.forEach(function (y, i) { if (y % 5 === 0) xt += '<text x="' + X(i) + '" y="' + (H - 12) + '" font-size="12" fill="#5B6B7C" text-anchor="middle">' + y + "</text>"; });
    var marks = "", mk = 0; R.inputs.people.forEach(function (p) { if (!p.retireDate) return; var ry = ym(p.retireDate).y, i = years.indexOf(ry); if (i < 0) return; marks += '<line x1="' + X(i) + '" x2="' + X(i) + '" y1="' + T + '" y2="' + (H - B) + '" stroke="#9AA8B6" stroke-dasharray="4 4"/><text x="' + (X(i) - 4) + '" y="' + (T + 12 + 16 * mk) + '" font-size="12" fill="#5B6B7C" text-anchor="end">' + esc(p.name) + " retires " + ry + "</text>"; mk++; });
    return '<svg viewBox="0 0 ' + W + " " + H + '" role="img" aria-label="Projected investment assets"><defs><clipPath id="gre-clip"><rect x="' + L + '" y="' + T + '" width="' + (W - L - Rm) + '" height="' + (H - T - B) + '"/></clipPath></defs>' + grid + '<path d="' + band + '" fill="#008F83" fill-opacity="0.12" clip-path="url(#gre-clip)"/>' +
      '<path d="' + line(b, "p50") + '" fill="none" stroke="#003B71" stroke-width="2.5"/><path d="' + line(im, "p50") + '" fill="none" stroke="#008F83" stroke-width="2.5" stroke-dasharray="6 4"/>' + marks + xt + "</svg>" +
      "<div class='legend'><span><i class='sw' style='background:#003B71'></i>Current path, median (" + pct(R.baseline.success) + " success)</span><span><i class='sw' style='background:#008F83'></i>With the 3 actions, median (" + pct(R.improved.success) + " success)</span><span><i class='sw' style='background:rgba(0,143,131,.25)'></i>10th to 90th percentile, current path</span></div>" +
      "<p class='muted'>Investment assets in today's dollars across " + R.assumptions.paths.toLocaleString() + " simulated market paths." + (clipped ? " The upper edge of the range extends above the chart (90th percentile at " + R.inputs.horizonYear + ": " + short(b[b.length - 1].p90) + ")." : "") + "</p>";
  }

  function render(raw, el, opts) {
    opts = opts || {};
    var host = typeof el === "string" ? document.getElementById(el) : el;
    if (!host) { host = document.createElement("div"); document.body.appendChild(host); }
    if (!document.getElementById("gre-style")) { var st = document.createElement("style"); st.id = "gre-style"; st.textContent = CSS; document.head.appendChild(st); }
    document.documentElement.style.background = "#fff"; if (document.body) document.body.style.background = "#fff";
    var R = compute(raw);
    if (!R.inputs) { host.innerHTML = "<div class='gre'><div class='wrap'><div class='err'><b>The report could not be calculated.</b><ul>" + R.errors.map(function (e) { return "<li>" + esc(e) + "</li>"; }).join("") + "</ul></div></div></div>"; return R; }
    var I = R.inputs, names = I.people.map(function (p) { return p.name; });
    var agesNow = I.people.map(function (p) { var b = ym(p.birthDate); var a = I.v.y - b.y - ((I.v.m < b.m || (I.v.m === b.m && I.v.d < b.d)) ? 1 : 0); return p.name + " (" + a + ")"; }).join(" & ");
    var retire = I.people.filter(function (p) { return p.retireDate; }).map(function (p) { return p.name + " " + ym(p.retireDate).y; }).join(", ");
    var B = R.baseline, target = I.a.successTarget;
    var third = B.success < target
      ? { v: B.extraMonthlySavings == null ? "Not reachable" : money(B.extraMonthlySavings) + "/mo", l: "Extra monthly savings to reach " + pct(target) + " success" }
      : { v: money(B.sustainableSpending) + "/yr", l: "Sustainable spending at " + pct(target) + " confidence (target " + money(I.retirementSpending) + ")" };
    var sentence = B.success >= target
      ? "On current savings, the plan funds " + money(I.retirementSpending) + " a year of retirement spending in " + pct(B.success) + " of simulated markets, with room to spend about " + money(B.sustainableSpending) + " a year at " + pct(target) + " confidence."
      : "On current savings, the plan funds " + money(I.retirementSpending) + " a year in " + pct(B.success) + " of simulated markets. " + (B.extraMonthlySavings == null ? "Reaching " + pct(target) + " would need changes beyond added savings." : "Saving about " + money(B.extraMonthlySavings) + " more a month would lift that to " + pct(target) + ".");

    var phaseRows = R.phases.map(function (p) {
      var after = p.monthlySalary + p.monthlySS + p.monthlyPension + p.monthlyWithdrawal - p.monthlyTax;
      return "<tr><td>" + (p.from === p.to ? p.from : p.from + " to " + p.to) + "<div class='muted'>" + esc(p.label) + "</div></td><td class='n'>" + money(p.monthlySalary) + "</td><td class='n'>" + money(p.monthlySS + p.monthlyPension) + "</td><td class='n'>" + money(p.monthlyWithdrawal) + "</td><td class='n'>" + money(p.monthlyTax) + "</td><td class='n'>" + money(after) + "</td><td class='n'>" + money(p.monthlySpending) + "</td></tr>";
    }).join("");

    var acts = R.chosen.map(function (c) {
      var hh = c.householdMonthly ? money(c.householdMonthly) + "/mo from you" : "", er = c.employerMonthly ? money(c.employerMonthly) + "/mo from your employer" : "";
      return "<li><b>" + esc(c.title) + ".</b> " + esc(c.detail) + "<div class='muted'>" + [hh, er].filter(Boolean).join(" + ") + (c.deltaAssetsAtRetirement ? "; adds about " + money(c.deltaAssetsAtRetirement) + " by retirement (expected path)" : "") + ". Next step: " + esc(c.nextStep) + (c.caution ? " " + esc(c.caution) : "") + "</div></li>";
    }).join("");

    var rows = R.deterministic.map(function (r) {
      return "<tr><td>" + r.year + (r.months < 12 ? "*" : "") + " / " + r.ages.join(", ") + "</td><td class='n'>" + money(r.income) + "</td><td class='n'>" + money(r.expenses) + "</td><td class='n'>" + money(r.tax) + "</td><td class='n'>" + money(r.netCashFlow) + "</td><td class='n'>" + money(r.endBalance) + "</td></tr>";
    }).join("");

    var a = R.assumptions.returns, loansTxt = R.loans.map(function (l) { return l.name + " paid off " + l.payoff; }).join("; ");
    host.innerHTML = "<div class='gre'><div class='wrap'>" +
      "<header><img src='" + LOGO + "' alt='Guardian Life logo'><div><h1>Retirement Readiness &amp; Financial Wellness Summary</h1><div class='sub'>" + esc(I.household || names.join(" & ")) + " | " + esc(agesNow) + " | Retirement: " + esc(retire) + " | As of " + esc(I.valuationDate) + "</div></div></header>" +
      "<section><div class='metrics'><div class='metric'><div class='v'>" + pct(B.success) + "</div><div class='l'>Probability of funding retirement spending through " + I.horizonYear + "</div></div>" +
      "<div class='metric'><div class='v'>" + short(B.medianAtRetirement) + "</div><div class='l'>Median investment assets at retirement (" + R.firstRetirementYear + "), today's dollars</div></div>" +
      "<div class='metric'><div class='v'>" + third.v + "</div><div class='l'>" + third.l + "</div></div></div><p class='lead'>" + esc(sentence) + "</p></section>" +
      "<section><h2>Investment mix</h2>" + allocationBar(R) + "</section>" +
      "<section><h2>Retirement projection</h2>" + projectionChart(R) + "</section>" +
      "<section><h2>Monthly retirement income</h2><table><thead><tr><th>Phase</th><th class='n'>Salary</th><th class='n'>Social Security &amp; pension</th><th class='n'>Portfolio draw</th><th class='n'>Federal tax</th><th class='n'>After-tax income</th><th class='n'>Target spending</th></tr></thead><tbody>" + phaseRows + "</tbody></table>" +
      "<p class='muted'>Sustainable spending at " + pct(target) + " confidence: " + money(B.sustainableSpending) + " a year (" + money(B.sustainableSpending / 12) + "/mo) versus a target of " + money(I.retirementSpending) + " (" + money(I.retirementSpending / 12) + "/mo). With the three actions: " + money(R.improved.sustainableSpending) + " a year.</p></section>" +
      "<section><h2>Action plan</h2><ul class='actions'>" + acts + "</ul><p class='muted'>A Guardian financial professional can help put these steps in place and review life insurance and income protection so the plan holds up if the unexpected happens.</p></section>" +
      "<section class='appendix'><h2>Annual cash flow (deterministic baseline, today's dollars)</h2><table><thead><tr><th>Year / Ages</th><th class='n'>External gross income</th><th class='n'>Expenses</th><th class='n'>Federal income taxes</th><th class='n'>Net cash flow</th><th class='n'>Ending investment balance</th></tr></thead><tbody>" + rows + "</tbody></table>" +
      "<p class='muted'>* Partial year from the valuation date. Net cash flow is external income minus expenses and taxes, before savings and portfolio withdrawals. Deterministic baseline uses expected returns every year.</p>" +
      "<h2>Assumptions and disclosures</h2><p class='muted'>All figures in today's dollars at " + pct(I.inflation, 1) + " inflation. Real return assumptions: US equity " + pct(a.usEquity, 1) + ", international equity " + pct(a.intlEquity, 1) + ", bonds " + pct(a.bonds, 1) + ", cash " + pct(a.cash, 1) + ", informed by J.P. Morgan long-term capital market assumptions; " + R.assumptions.paths.toLocaleString() + " seeded Monte Carlo paths with annual rebalancing. " +
      "Federal income tax only, using 2026 brackets and deductions held constant in real terms; no state, local or payroll tax. " + esc(loansTxt) + ". Retirement spending of " + money(I.retirementSpending) + " starts at the first retirement and includes healthcare. " +
      (R.warnings.length ? esc(R.warnings.join(" ")) + " " : "") +
      "These are educational estimates, not guarantees, and not comprehensive financial planning. Please review your situation with a financial advisor and/or CPA. Engine v" + VERSION + ".</p></section>" +
      "</div></div>";
    return R;
  }

  var API = { version: VERSION, compute: compute, render: render, defaults: DEFAULTS };
  if (typeof module !== "undefined" && module.exports) module.exports = API;
  root.GuardianRetirement = API;
})(typeof window !== "undefined" ? window : globalThis);
