/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
import Mathlib.Tactic.SplitIfs

/-!
# Hand specification of the close rewards of `accounting/liquidation.rs`

Hand specification of the close rewards of `accounting/liquidation.rs` (programs/engine at the
program candidate d8a4d29f): `candidate_accrue_close_reward_vnext` (liquidation.rs:23),
`candidate_claim_close_reward_vnext` (:51) and `candidate_forfeit_close_reward_vnext` (:118), on
integers below 2^64; nothing here is extracted. A close reward holds the liquidation and
settlement atoms owed to a settler; a claim pays them out of the market's recognized collateral.

A hand-written model: `Interface.CloseReward` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.CloseReward

/-- The errors these functions raise: `StateVersionMismatch` (35), `Overflow` (12),
    `NoFeesToClaim` (4) and `CollateralConservationViolation` (77). -/
inductive RwErr
  | version
  | overflow
  | noFees
  | conservation
  deriving DecidableEq, Repr

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The fields of a close reward these functions read or write: the liquidation atoms, the
    settlement atoms, the settlement epoch, the reward revision and the paid nonce. -/
structure Reward where
  liq : Nat
  settle : Nat
  epoch : Nat
  rev : Nat
  nonce : Nat
  deriving DecidableEq, Repr

/-- `candidate_accrue_close_reward_vnext`: refused (`StateVersionMismatch`) unless `expected` is
    the reward's revision. A liquidation accrual (`settlement` false) adds `atoms` to the
    liquidation atoms. A settlement accrual adds them to the settlement atoms of the epoch
    `epoch`: in another epoch than the reward's, the settlement atoms start again from 0, and the
    reward's epoch becomes `epoch`. The revision grows by one; each sum above `2^64 − 1` is
    `Overflow`. -/
def accrue (r : Reward) (settlement : Bool) (atoms expected epoch : Nat) : Except RwErr Reward :=
  if r.rev ≠ expected then .error .version
  else if settlement then
    (if U64_MAX < (if r.epoch = epoch then r.settle else 0) + atoms then .error .overflow
     else if U64_MAX < r.rev + 1 then .error .overflow
     else .ok { r with settle := (if r.epoch = epoch then r.settle else 0) + atoms, epoch := epoch,
                       rev := r.rev + 1 })
  else
    (if U64_MAX < r.liq + atoms then .error .overflow
     else if U64_MAX < r.rev + 1 then .error .overflow
     else .ok { r with liq := r.liq + atoms, rev := r.rev + 1 })

/-- The fields of a market margin account a claim reads or writes: the settlement reward epoch,
    the payable atom claims, the recognized raw atoms, the pending settler reward atoms and the
    market revision. -/
structure Margin where
  epoch : Nat
  payable : Nat
  recognized : Nat
  pending : Nat
  rev : Nat
  deriving DecidableEq, Repr

/-- A claim candidate: the reward and the margin fields after the claim, the payout and the vault
    balance expected after it. -/
structure Claim where
  reward : Reward
  payable : Nat
  recognized : Nat
  pending : Nat
  mrev : Nat
  payout : Nat
  vaultAfter : Nat
  deriving DecidableEq, Repr

/-- The settlement atoms a claim pays: the reward's, when its epoch is the margin's settlement
    reward epoch, else none. -/
def settlePaid (r : Reward) (m : Margin) : Nat := if r.epoch = m.epoch then r.settle else 0

/-- `candidate_claim_close_reward_vnext`, with `same` the test that the reward and the margin name
    the same market, incarnation, collateral descriptor and descriptor hash. Refused
    (`StateVersionMismatch`) unless `same` holds and the reward's revision and paid nonce are the
    expected ones. The payout is the liquidation atoms plus the settlement atoms of the margin's
    epoch (`Overflow` above `2^64 − 1`); a claim with no payout and no settlement atoms is
    `NoFeesToClaim`. `CollateralConservationViolation` when the vault holds less than the
    recognized raw atoms, or the payout is above the payable claims or the recognized raw atoms.
    Then the reward's two amounts go to 0 and its revision and paid nonce grow by one (`Overflow`);
    the pending settler reward atoms lose the settlement atoms paid
    (`CollateralConservationViolation` when fewer); the payable claims and the recognized raw atoms
    lose the payout; the market revision grows by one (`Overflow`); the vault expected after is the
    vault minus the payout. -/
def claim (r : Reward) (m : Margin) (same : Bool) (vault expRev expNonce : Nat) :
    Except RwErr Claim :=
  if same = false ∨ r.rev ≠ expRev ∨ r.nonce ≠ expNonce then .error .version
  else if U64_MAX < r.liq + settlePaid r m then .error .overflow
  else if r.liq + settlePaid r m = 0 ∧ r.settle = 0 then .error .noFees
  else if vault < m.recognized ∨ m.payable < r.liq + settlePaid r m ∨
      m.recognized < r.liq + settlePaid r m then .error .conservation
  else if U64_MAX < r.rev + 1 then .error .overflow
  else if U64_MAX < r.nonce + 1 then .error .overflow
  else if m.pending < settlePaid r m then .error .conservation
  else if U64_MAX < m.rev + 1 then .error .overflow
  else .ok
    { reward := { r with liq := 0, settle := 0, rev := r.rev + 1, nonce := r.nonce + 1 }
      payable := m.payable - (r.liq + settlePaid r m)
      recognized := m.recognized - (r.liq + settlePaid r m)
      pending := m.pending - settlePaid r m
      mrev := m.rev + 1
      payout := r.liq + settlePaid r m
      vaultAfter := vault - (r.liq + settlePaid r m) }

/-- `candidate_forfeit_close_reward_vnext`: the claim, with the payable claims and the recognized
    raw atoms of the margin left as they were. -/
def forfeit (r : Reward) (m : Margin) (same : Bool) (vault expRev expNonce : Nat) :
    Except RwErr Claim :=
  match claim r m same vault expRev expNonce with
  | .error e => .error e
  | .ok c => .ok { c with payable := m.payable, recognized := m.recognized }

/-! ## Properties -/

/-- A successful claim pays the liquidation atoms and the settlement atoms of the margin's epoch;
    the payout is at most the payable claims, at most the recognized raw atoms, which are at most
    the vault; the payable claims, the recognized raw atoms and the vault each lose exactly the
    payout, and the pending settler reward atoms exactly the settlement atoms paid; the reward
    owes nothing after it, and its revision, its paid nonce and the market revision grow by one. -/
theorem claim_ok {r : Reward} {m : Margin} {same : Bool} {vault expRev expNonce : Nat} {c : Claim}
    (h : claim r m same vault expRev expNonce = .ok c) :
    same = true ∧ r.rev = expRev ∧ r.nonce = expNonce ∧
    c.payout = r.liq + settlePaid r m ∧ c.payout ≤ m.payable ∧ c.payout ≤ m.recognized ∧
    m.recognized ≤ vault ∧
    c.payable + c.payout = m.payable ∧ c.recognized + c.payout = m.recognized ∧
    c.vaultAfter + c.payout = vault ∧ c.pending + settlePaid r m = m.pending ∧
    c.reward = { r with liq := 0, settle := 0, rev := r.rev + 1, nonce := r.nonce + 1 } ∧
    c.mrev = m.rev + 1 := by
  unfold claim at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  cases h
  have hs : same = true := by
    cases same
    · exact absurd (Or.inl rfl) h1
    · rfl
  have hr : r.rev = expRev := Classical.byContradiction fun hc => h1 (Or.inr (Or.inl hc))
  have hn : r.nonce = expNonce := Classical.byContradiction fun hc => h1 (Or.inr (Or.inr hc))
  dsimp only
  refine ⟨hs, hr, hn, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ <;> omega

/-- A successful forfeit pays nothing out of the market: the payable claims and the recognized raw
    atoms are those of the margin; the pending settler reward atoms lose the settlement atoms of
    the margin's epoch, and the reward owes nothing after it. -/
theorem forfeit_ok {r : Reward} {m : Margin} {same : Bool} {vault expRev expNonce : Nat}
    {c : Claim} (h : forfeit r m same vault expRev expNonce = .ok c) :
    c.payable = m.payable ∧ c.recognized = m.recognized ∧ c.pending + settlePaid r m = m.pending ∧
    c.reward = { r with liq := 0, settle := 0, rev := r.rev + 1, nonce := r.nonce + 1 } := by
  unfold forfeit at h
  split at h
  · cases h
  · rename_i c0 h0
    cases h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hp, hr, -⟩ := claim_ok h0
    exact ⟨rfl, rfl, hp, hr⟩

set_option linter.deprecated false in
/-- A claim or a forfeit is refused when the reward's revision or paid nonce is not the expected
    one. -/
theorem claim_version {r : Reward} {m : Margin} {same : Bool} {vault expRev expNonce : Nat}
    (h : r.rev ≠ expRev ∨ r.nonce ≠ expNonce) :
    claim r m same vault expRev expNonce = .error .version ∧
      forfeit r m same vault expRev expNonce = .error .version := by
  have hc : claim r m same vault expRev expNonce = .error .version := by
    unfold claim; rw [if_pos (by rcases h with h | h <;> simp [h])]
  refine ⟨hc, ?_⟩
  unfold forfeit; rw [hc]

set_option linter.deprecated false in
/-- A successful accrual adds exactly `atoms` to the pending amount of its kind and grows the
    revision by one; a liquidation accrual keeps the settlement atoms and epoch; a settlement
    accrual keeps the liquidation atoms, and in a new epoch the settlement atoms are `atoms`. -/
theorem accrue_ok {r n : Reward} {settlement : Bool} {atoms expected epoch : Nat}
    (h : accrue r settlement atoms expected epoch = .ok n) :
    r.rev = expected ∧ n.rev = r.rev + 1 ∧ n.nonce = r.nonce ∧
    (settlement = false → n.liq = r.liq + atoms ∧ n.settle = r.settle ∧ n.epoch = r.epoch) ∧
    (settlement = true → n.liq = r.liq ∧ n.epoch = epoch ∧
      n.settle = (if r.epoch = epoch then r.settle else 0) + atoms) := by
  unfold accrue at h
  by_cases h1 : r.rev ≠ expected
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  have he : r.rev = expected := Classical.byContradiction h1
  cases settlement
  · simp only [Bool.false_eq_true, ite_false] at h
    split_ifs at h with h2 h3
    cases h
    exact ⟨he, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun hc => absurd hc (by simp)⟩
  · simp only [ite_true] at h
    generalize hs0 : (if r.epoch = epoch then r.settle else 0) = s0 at h
    split_ifs at h with h2 h3
    cases h
    exact ⟨he, rfl, rfl, fun hc => absurd hc (by simp), fun _ => ⟨rfl, rfl, rfl⟩⟩

end RealSpec.CloseReward
