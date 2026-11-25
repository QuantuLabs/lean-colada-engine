/-
  Kani harness 56 (`proof_keeper_crank_charges_elapsed_slots_without_forgiveness`, kani.rs:2699):
  the harness's fixture is rebuilt on the executable model at `MAX_ACCOUNTS = 4` (`kani.rs:43`)
  and the kernel runs `keeper_crank` for every slot the harness admits, with every assertion of
  the harness checked after the call.
-/
import ColadaEngine.Percolator.Kani.FinalFF2
import ColadaEngine.Percolator.Kani.FinalFL

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani ColadaEngine.Percolator.KaniFL
set_option Elab.async false

/-- `kani.rs:2700–2709`: fee 1 per slot; one user (slot 0) with capital 10^6 written directly,
    vault 10^6, `last_fee_slot` 0; `sync_engine_aggregates`. -/
def h56Pre : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 kaniFeeParams
  let (e, user) ← (add_user e 0).toOption
  let e := setCap e user 1000000
  let e := { e with vault := 1000000 }
  let e := setAcct e user { acct e user with last_fee_slot := 0 }
  pure (syncAggregates e, user)

/-- Every assertion of the harness after `keeper_crank(user, now, 10^6, 0, false)`. -/
def h56Post (e e' : RiskEngine) (user now : Nat) (out : CrankOutcome) : Bool :=
  decide (out.slots_forgiven = 0) && decide ((acct e' user).last_fee_slot = now) &&
  decide ((acct e' user).last_fee_slot ≤ now) &&
  out.caller_settle_ok &&
    decide (e'.insurance_fund.balance = e.insurance_fund.balance + now)

def h56CheckOf (S : Option (RiskEngine × Nat)) (now : Nat) : Bool :=
  match S with
  | some (e, user) =>
    decide (now > e.last_crank_slot) &&
    match (keeper_crank 4 user now 1000000 0 false).exec e with
    | (.ok out, e') => h56Post e e' user now out
    | (.error _, _) => false
  | none => false

def h56Check (now : Nat) : Bool := h56CheckOf h56Pre now

theorem h56CheckOf_sound {S : Option (RiskEngine × Nat)} {now : Nat} (h : h56CheckOf S now = true) :
    ∃ e user, S = some (e, user) ∧ now > e.last_crank_slot ∧
      ∃ out e', (keeper_crank 4 user now 1000000 0 false).exec e = (.ok out, e') ∧
        out.slots_forgiven = 0 ∧ (acct e' user).last_fee_slot = now ∧
        (acct e' user).last_fee_slot ≤ now ∧
        out.caller_settle_ok = true ∧
          e'.insurance_fund.balance = e.insurance_fund.balance + now := by
  cases S with
  | none => cases h
  | some p =>
    obtain ⟨e, user⟩ := p
    unfold h56CheckOf at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hlt, h⟩ := h
    refine ⟨e, user, rfl, of_decide_eq_true hlt, ?_⟩
    split at h
    · next out e' hx =>
      unfold h56Post at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      exact ⟨out, e', hx, h1, h2, h3, h4, h5⟩
    · cases h

theorem h56c0 : allFrom (fun x => h56Check x.toNat) 1 100 = true := by decide +kernel
theorem h56c1 : allFrom (fun x => h56Check x.toNat) 101 100 = true := by decide +kernel
theorem h56c2 : allFrom (fun x => h56Check x.toNat) 201 100 = true := by decide +kernel
theorem h56c3 : allFrom (fun x => h56Check x.toNat) 301 100 = true := by decide +kernel
theorem h56c4 : allFrom (fun x => h56Check x.toNat) 401 100 = true := by decide +kernel
theorem h56c5 : allFrom (fun x => h56Check x.toNat) 501 100 = true := by decide +kernel
theorem h56c6 : allFrom (fun x => h56Check x.toNat) 601 100 = true := by decide +kernel
theorem h56c7 : allFrom (fun x => h56Check x.toNat) 701 100 = true := by decide +kernel
theorem h56c8 : allFrom (fun x => h56Check x.toNat) 801 100 = true := by decide +kernel
theorem h56c9 : allFrom (fun x => h56Check x.toNat) 901 100 = true := by decide +kernel

theorem h56Check_all {now : Nat} (h1 : 0 < now) (h2 : now ≤ 1000) : h56Check now = true := by
  have hc : ∀ (lo : Int) (c : allFrom (fun x => h56Check x.toNat) lo 100 = true),
      lo ≤ (now : Int) → (now : Int) < lo + 100 → h56Check now = true := fun lo c a b => by
    simpa using allFrom_sound c (now : Int) a b
  by_cases a1 : now ≤ 100
  · exact hc 1 h56c0 (by omega) (by omega)
  by_cases a2 : now ≤ 200
  · exact hc 101 h56c1 (by omega) (by omega)
  by_cases a3 : now ≤ 300
  · exact hc 201 h56c2 (by omega) (by omega)
  by_cases a4 : now ≤ 400
  · exact hc 301 h56c3 (by omega) (by omega)
  by_cases a5 : now ≤ 500
  · exact hc 401 h56c4 (by omega) (by omega)
  by_cases a6 : now ≤ 600
  · exact hc 501 h56c5 (by omega) (by omega)
  by_cases a7 : now ≤ 700
  · exact hc 601 h56c6 (by omega) (by omega)
  by_cases a8 : now ≤ 800
  · exact hc 701 h56c7 (by omega) (by omega)
  by_cases a9 : now ≤ 900
  · exact hc 801 h56c8 (by omega) (by omega)
  · exact hc 901 h56c9 (by omega) (by omega)

/-- **Harness 56 holds as stated**, for every `now_slot` the harness admits (`0 < now ≤ 1000`,
    `now > last_crank_slot`): `keeper_crank(user, now, 10^6, 0, false)` succeeds, reports no
    forgiven slot, advances the user's `last_fee_slot` to exactly `now` (so never past it), the
    caller's settlement succeeds (so the harness's conditional assertion is never vacuous), and
    the insurance fund grows by exactly `now` — the maintenance fee of 1 per slot over the `now`
    elapsed slots, nothing forgiven and nothing charged twice. -/
theorem kani56_crank_charges_elapsed_slots {now : Nat} (h1 : 0 < now) (h2 : now ≤ 1000) :
    ∃ e user, h56Pre = some (e, user) ∧ now > e.last_crank_slot ∧
      ∃ out e', (keeper_crank 4 user now 1000000 0 false).exec e = (.ok out, e') ∧
        out.slots_forgiven = 0 ∧ (acct e' user).last_fee_slot = now ∧
        (acct e' user).last_fee_slot ≤ now ∧
        out.caller_settle_ok = true ∧
          e'.insurance_fund.balance = e.insurance_fund.balance + now :=
  h56CheckOf_sound (h56Check_all h1 h2)

end ColadaEngine.Percolator.KaniFM
