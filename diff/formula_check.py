#!/usr/bin/env python3
"""Checks the closed-form formulas of docs/VECTORS.md (and of the earlier Lean draft) against
diff/vectors/*.jsonl. Prints one line per check: name, rows checked, mismatches, first mismatch."""
import json, sys, os

D = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vectors")
Q64, Q32, E6, BPS, CF = 2**64, 2**32, 10**6, 10**4, 5000
PMAX = (2**64 - 1) << 32
SC = {6: 10**6, 7: 10**7, 8: 10**8, 9: 10**9}
def cdiv(a, b): return -((-a) // b)
def rows(name):
    with open(os.path.join(D, name + ".jsonl")) as f:
        next(f)
        for l in f:
            yield json.loads(l)
I = int
results = []
def check(label, name, fn):
    n = bad = 0; first = None
    for r in rows(name):
        v = fn(r["in"], r["out"])
        if v is None: continue
        n += 1
        if not v:
            bad += 1
            first = first or r
    results.append((label, n, bad, first))

def ok(o): return o.get("ok")

# U256 division: exact ceil for every denominator, including >= 2^255; only error is ZeroDenominator.
check("div_ceil_bounded = ceil(n/d), err iff d=0", "math.U256.div_ceil_bounded",
      lambda i, o: (o == {"err": "ZeroDenominator"}) if I(i["denominator"]) == 0 else ok(o) == str(cdiv(I(i["self"]), I(i["denominator"]))))
check("mul_q64_floor", "math.mul_q64_floor", lambda i, o: (
    o == {"err": "ZeroPrice"} if I(i["left"]) * I(i["right"]) == 0 else
    (ok(o) == str(I(i["left"]) * I(i["right"]) // Q64)) if I(i["left"]) * I(i["right"]) // Q64 < 2**128 else o == {"err": "InvalidNarrowing"}))
check("mul_q64_ceil", "math.mul_q64_ceil", lambda i, o: (
    o == {"err": "ZeroPrice"} if I(i["left"]) * I(i["right"]) == 0 else
    (ok(o) == str(cdiv(I(i["left"]) * I(i["right"]), Q64))) if cdiv(I(i["left"]) * I(i["right"]), Q64) < 2**128 else o == {"err": "InvalidNarrowing"}))
def qf(i):
    d = I(i["collateral_decimals"]); p = I(i.get("price_q64", i.get("p_lo_q64", 0)))
    return d, p
check("quote_e6_floor_wide = atoms*p*1e6/(s*2^64)", "math.quote_e6_floor_wide", lambda i, o:
      ok(o) == str(I(i["atoms"]) * I(i["price_q64"]) * E6 // (SC[I(i["collateral_decimals"])] * Q64)) if "ok" in o else None)
check("atoms_debit_ceil_wide = ceil(q*s*2^64/(p*1e6)); OutOfEnvelope iff q*s >= 2^192", "math.atoms_debit_ceil_wide", lambda i, o: None if I(i["collateral_decimals"]) not in SC or I(i["price_q64"]) == 0 else (
      (o == {"err": "OutOfEnvelope"}) if I(i["quote_e6_wide"]) * SC[I(i["collateral_decimals"])] >= 2**192 else
      ok(o) == str(cdiv(I(i["quote_e6_wide"]) * SC[I(i["collateral_decimals"])] * Q64, I(i["price_q64"]) * E6))))
check("atoms_payout_floor_wide = floor(q*s*2^64/(p*1e6))", "math.atoms_payout_floor_wide", lambda i, o: None if I(i["collateral_decimals"]) not in SC or I(i["price_q64"]) == 0 else (
      (o == {"err": "OutOfEnvelope"}) if I(i["quote_e6_wide"]) * SC[I(i["collateral_decimals"])] >= 2**192 else
      ok(o) == str(I(i["quote_e6_wide"]) * SC[I(i["collateral_decimals"])] * Q64 // (I(i["price_q64"]) * E6))))
check("credited = quoteFloor*5000/10000", "math.credited_quote_e6_wide", lambda i, o:
      ok(o) == str(I(i["atoms"]) * I(i["p_lo_q64"]) * E6 // (SC[I(i["collateral_decimals"])] * Q64) * CF // BPS) if "ok" in o else None)
def opn(i, o):
    if "ok" not in o: return None
    s = SC[I(i["collateral_decimals"])]; p = I(i["prices"]["p_lo"])
    pre = cdiv(I(i["initial_margin_quote_e6"]) * BPS, CF)
    return ok(o) == {"required_pre_haircut_quote_e6_wide": str(pre), "required_allocation_atoms": str(cdiv(pre * s * Q64, p * E6))}
check("open requirement = debitCeil(ceil(im*1e4/5000))", "math.open_pre_haircut_requirement", opn)
def fdp(i, o):
    if "ok" not in o: return None
    x = ok(o); loss = I(i["loss_quote_e6"]); e = I(i["eligible_atoms"]); s = SC[I(i["collateral_decimals"])]; p = I(i["prices"]["p_lo"])
    theo = cdiv(loss * s * Q64, p * E6)
    deb, cov, unc = I(x["debited_atoms"]), I(x["covered_loss_quote_e6"]), I(x["uncovered_loss_quote_e6"])
    qfl = deb * p * E6 // (s * Q64)
    draft = (theo, loss, 0) if theo <= e else (e, min(e * p * E6 // (s * Q64), loss), loss - min(e * p * E6 // (s * Q64), loss))
    return (I(x["theoretical_debit_atoms_wide"]) == theo and (deb, cov, unc) == draft and cov + unc == loss
            and deb <= e and cov <= qfl and (unc == 0 or deb == e))
check("final_debit_partition = draft finalDebit + L4 soundness", "math.final_debit_partition", fdp)
check("final_debit_partition: partial => covered < loss (cap never binds)", "math.final_debit_partition",
      lambda i, o: None if "ok" not in o or I(ok(o)["debited_atoms"]) == I(ok(o)["theoretical_debit_atoms_wide"]) else I(ok(o)["covered_loss_quote_e6"]) < I(i["loss_quote_e6"]))
def sfill(i, o):
    x, p, ref, buy = I(i["x"]), I(i["p"]), I(i["ref_q32"]), i["buy"]
    if x == 0 or p == 0: return None
    v = I(ok(o))
    if buy:
        s = max(p * Q32, ref); exact = cdiv(max(cdiv(s * x, p), s), Q32)
        return v == min(exact, 2**64 - 1) and v >= x and v >= p
    s = min(p * Q32, ref); exact = max(min(s * x // p, s) // Q32, 1)
    return v == exact and 1 <= v <= min(x, p)
check("secure_fill = draft secureFill (buy saturates at u64::MAX) + L8 against trader", "math.secure_fill", sfill)
def rstep(i, o):
    if "panic" in o or i["mode"] == "Frozen": return None
    r = i["r"]; ref = I(r["ref_q32"]); v = I(o["ok"]["ref_q32"])
    if ref > PMAX: return None
    return v <= PMAX and abs(v - ref) * 100 <= ref
check("secure_reference_step: L9 move <= 1% and stays <= P_MAX (ref <= P_MAX)", "math.secure_reference_step", rstep)
def rpanic(i, o):
    return ("panic" in o) <= (I(i["r"]["ref_q32"]) > PMAX)
check("secure_reference_step: panic only if ref_q32 > SECURE_P_MAX_Q32", "math.secure_reference_step", rpanic)
def rfull(i, o):
    if "panic" in o: return None
    r = i["r"]; ref, rs, ru = I(r["ref_q32"]), I(r["slot"]), I(r["unix"])
    p, slot, unix, mode = I(i["p"]), I(i["slot"]), I(i["unix"]), i["mode"]
    if mode == "Frozen": return o["ok"] == r
    du = max(unix - ru, 0) * 1000
    ds = max(slot - rs, 0) * 400
    num = min(200 * min(du, ds), 100 * 3600000)
    delta = ref * num // (10000 * 3600000)
    lo, hi = ref - delta, min(ref + delta, PMAX)
    pq = p << 32
    at = lambda v: {"lifted": r["lifted"], "ref_q32": str(v), "slot": str(max(rs, slot)), "unix": str(max(ru, unix))}
    if lo <= pq <= hi: exp = at(pq)
    elif delta == 0 and mode == "Fresh": exp = r
    else: exp = at(min(max(pq, lo), hi))
    return o["ok"] == exp
check("secure_reference_step = closed form (all modes, incl. hold)", "math.secure_reference_step", rfull)
def fstep(i, o):
    if "ok" not in o or i["accrued_slots"] == "0": return None
    x = ok(o); idx, c = I(i["cumulative_funding_index_q64_64"]), I(i["funding_index_pre_division_remainder"])
    rate, k = I(i["funding_rate_q64_64_per_9000_slots"]), I(i["accrued_slots"])
    if abs(c) >= 9000: return None
    i2, c2 = I(x["cumulative_funding_index_q64_64"]), I(x["funding_index_pre_division_remainder"])
    return i2 * 9000 + c2 == idx * 9000 + c + rate * k and abs(c2) < 9000
check("funding step L5 exact (|carry|<9000)", "funding.funding_index_step_q64_64", fstep)
def fpnl(i, o):
    if "ok" not in o or i["signed_size"] == "0": return None
    num = -(I(i["signed_size"]) * (I(i["current_funding_index_q64_64"]) - I(i["entry_funding_index_q64_64"]))) + I(i["carried_remainder_quote_q64_64"])
    return ok(o) == [str(num // Q64), str(num % Q64)]
check("funding pnl = draft fundingPnl (fdiv)", "funding.funding_pnl_for_signed_size_values", fpnl)

w = max(len(r[0]) for r in results)
fail = 0
for label, n, bad, first in results:
    print(f"{label:<{w}}  rows={n:<6} mismatches={bad}" + (f"  first={json.dumps(first)}" if first else ""))
    fail += bad
sys.exit(1 if fail else 0)
