/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Pool

/-!
# Headline theorems on the extracted LP pool functions

Headline theorems on the extracted LP pool functions, from `Interface.Pool` and the
specifications of `Spec/PoolM.lean`, `Spec/PoolFeeM.lean` and `Spec/PoolCountM.lean`.

Rust source: `accounting/pool.rs` and `state/accounts.rs` under `programs/engine/src` at commit
d8a4d29f, as `Interface.Pool` gives it.

The theorems take the `Refines` statements of `Interface.Pool` as hypotheses; the extracted code and
the proofs that it satisfies them are kept outside this repository.

The last group is on the specification `checkpointFees` alone (`accounting/pool.rs:107`, the same
at d8a4d29f and 5b65de6c): successive checkpoints of one position over accumulator advances
`d₁ … d_k` against one checkpoint over the whole advance, the answer of each and the difference
of their credits. It does not state which checkpoint sequences the program makes.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Pool
open Interface.Pool RealSpec.PoolM RealSpec.PoolFeeM RealSpec.PoolCountM

variable {m : Model}

/-- An `Except` whose `mapError` is `.ok w` is `.ok w` (`Interface.mapError_ok`). -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {w : α}
    (h : x.mapError f = .ok w) : x = .ok w :=
  Interface.mapError_ok h

/-- A successful deposit `vnext_pool_add a c s mo d` mints `n` shares, the contribution's exact
    proportion `c · s / d` rounded down: `n · d ≤ c · s < (n + 1) · d`, at least 1 and at least
    `mo`. The backing and the recognized atoms rise by exactly `c`, and the free user atoms of the
    account are the same before and after. -/
theorem pool_add_shares (h : Refines m) {a : m.MM} {c s mo d : Std.U64} {k : m.AddOut}
    (hx : m.vnext_pool_add a c s mo d = ok (.Ok k)) :
    (m.minted k).val * d.val ≤ c.val * s.val ∧ c.val * s.val < ((m.minted k).val + 1) * d.val ∧
    1 ≤ (m.minted k).val ∧ mo.val ≤ (m.minted k).val ∧
    (m.margin (m.addMargin k)).backing = (m.margin a).backing + c.val ∧
    (m.margin (m.addMargin k)).recognized = (m.margin a).recognized + c.val ∧
    freeUserAtoms (m.margin (m.addMargin k)) (m.margin (m.addMargin k)).recognized =
      freeUserAtoms (m.margin a) (m.margin a).recognized := by
  have hs := mapError_ok ((h.vnext_pool_add a c s mo d).ok_spec hx)
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -, -, h7, h8⟩ := poolAdd_ok hs
  exact ⟨h1, h2, h3, h4, h5, h6, h8.trans h7.symm⟩

/-- A successful close `vnext_pool_close a pf` was on an active or settled account whose
    recognized atoms were exactly its backing plus the pending fees `pf`; the account it returns
    has zero backing, claims and recognized atoms and a revision one higher. -/
theorem pool_close_ok (h : Refines m) {a : m.MM} {pf : Std.U64} {k : m.MM}
    (hx : m.vnext_pool_close a pf = ok (.Ok k)) :
    m.closable a = true ∧ (m.margin a).recognized = (m.margin a).backing + pf.val ∧
    (m.margin k).recognized = 0 ∧ (m.margin k).backing = 0 ∧ (m.margin k).claims = 0 ∧
    (m.margin k).revision = (m.margin a).revision + 1 :=
  poolClose_ok (mapError_ok ((h.vnext_pool_close a pf).ok_spec hx))

/-- The LP fee claim of `sh` shares for an accumulator growth `d` (Q64) is the exact amount
    `sh · d / 2^64` rounded down: the pool never pays more than the exact share, and less than one
    atom less. -/
theorem fee_claim_floor (h : Refines m) {sh : Std.U64} {d : Std.U128} {v : Std.U64}
    (hx : m.pool_lp_fee_claim_delta sh d = ok (.Ok v)) :
    v.val * 2 ^ 64 ≤ sh.val * d.val ∧ sh.val * d.val < (v.val + 1) * 2 ^ 64 := by
  have hs := mapError_ok ((h.pool_lp_fee_claim_delta sh d).ok_spec hx)
  unfold feeClaimDelta at hs
  split at hs
  · cases hs
  · have hv : sh.val * d.val / 2 ^ 64 = v.val := Except.ok.inj hs
    rw [← hv]
    exact ⟨Nat.div_mul_le_self _ _, by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (Nat.two_pow_pos 64)⟩

/-- After a checkpoint that answers `v` at the accumulator `acc`, the pending claim of the
    written position at the same accumulator is `v` again: a second checkpoint credits nothing. -/
theorem checkpoint_then_pending (h : Refines m) {p : m.Pos} {acc : Std.U128}
    {k : m.Pos} {v : Std.U64} (hx : m.checkpoint_pool_lp_position_fees p acc = ok (.Ok v, k)) :
    ∃ w, m.pending_pool_lp_position_fee_claim k acc = ok (.Ok w) ∧ w.val = v.val := by
  obtain ⟨r, k', he, hr, hc, hp, hsh⟩ := h.checkpoint_fees p acc
  rw [hx] at he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective he)
  unfold checkpointFees at hr hc hp
  generalize hq : pendingClaim (m.shares p).val (m.pending p).val (m.checkpoint p) acc.val = q
      at hr hc hp
  cases q with
  | error e => cases hr
  | ok x =>
    simp only [Interface.readR, Except.mapError] at hr hc hp
    have hxv : v.val = x := Except.ok.inj hr
    have h2 := checkpoint_twice hq
    obtain ⟨y, hy, hyr⟩ := h.pending_claim k acc
    rw [hsh, hc, hp, ← hxv] at hyr
    rw [← hxv] at h2
    rw [h2] at hyr
    cases y with
    | Ok w => exact ⟨w, hy, Except.ok.inj hyr⟩
    | Err e => cases hyr

/-- For every count up to `COUNT_MAX = 2^48 − 1`, the encoder answers six bytes and the decoder
    reads the same count back from them. -/
theorem decode_encode (h : Refines m) {v : Std.U64} (hv : v.val ≤ COUNT_MAX) :
    ∃ raw w, m.encode_count v = ok (.Ok raw) ∧ m.decode_count raw = ok (.Ok w) ∧ w.val = v.val := by
  obtain ⟨raw, he, hval⟩ := h.encode_value v hv
  obtain ⟨w, hd, hw⟩ := h.decode_count raw
  exact ⟨raw, w, he, hd, hw.trans hval⟩

/-- Successive calls of `checkpoint_pool_lp_position_fees` (accounting/pool.rs:107), as
    `checkpointFees` states it, on one position whose shares stay `shares`: the accumulator of
    each call is the checkpoint the previous call wrote plus the next advance of the list. The
    answer is the pending claim and the checkpoint after the last call, or the refusal of the
    first call that refuses (a refused call writes nothing and no later call is made). Each call
    is a separate instruction of the program; which sequences the program makes is not stated. -/
def checkpointPath (shares pending checkpoint : Nat) : List Nat → Except PoolError (Nat × Nat)
  | [] => .ok (pending, checkpoint)
  | d :: ds =>
    match checkpointFees shares pending checkpoint (checkpoint + d) with
    | (.ok _, c, p) => checkpointPath shares p c ds
    | (.error e, _, _) => .error e

/-- One checkpoint at the accumulator `c + d`, an advance `d` over the checkpoint `c`, on every
    input: it credits `⌊s · d / 2^64⌋` and succeeds exactly when `s · d < 2^128` and the new
    pending claim is below `2^64`; otherwise it refuses with `Overflow` and writes nothing. -/
theorem checkpointFees_advance (s p c d : Nat) :
    checkpointFees s p c (c + d) =
      if s * d < 2 ^ 128 ∧ p + s * d / 2 ^ 64 < 2 ^ 64 then
        (.ok (p + s * d / 2 ^ 64), c + d, p + s * d / 2 ^ 64)
      else (.error .overflow, c, p) := by
  have hc : ¬ c + d < c := by omega
  by_cases h1 : 2 ^ 128 ≤ s * d
  · have hn : ¬ (s * d < 2 ^ 128 ∧ p + s * d / 2 ^ 64 < 2 ^ 64) := fun h => by omega
    simp only [checkpointFees, pendingClaim, feeClaimDelta, hc, h1, hn, ↓reduceIte,
      Nat.add_sub_cancel_left]
  · by_cases h2 : 2 ^ 64 ≤ p + s * d / 2 ^ 64
    · have hn : ¬ (s * d < 2 ^ 128 ∧ p + s * d / 2 ^ 64 < 2 ^ 64) := fun h => by omega
      simp only [checkpointFees, pendingClaim, feeClaimDelta, hc, h1, h2, hn, ↓reduceIte,
        Nat.add_sub_cancel_left]
    · have hy : s * d < 2 ^ 128 ∧ p + s * d / 2 ^ 64 < 2 ^ 64 := ⟨by omega, by omega⟩
      simp only [checkpointFees, pendingClaim, feeClaimDelta, hc, h1, h2, hy, ↓reduceIte,
        Nat.add_sub_cancel_left, and_self]

/-- An advance of the list is at most the whole advance. -/
theorem advance_le_sum {ds : List Nat} {d : Nat} (h : d ∈ ds) : d ≤ ds.sum := by
  induction ds with
  | nil => exact nomatch h
  | cons x xs ih =>
    rw [List.sum_cons]
    cases h with
    | head => omega
    | tail _ h' => have := ih h'; omega

/-- Successive checkpoints on every input, from a pending claim `p < 2^64`: the calls all succeed
    exactly when every `s · dᵢ < 2^128` and `p` plus the sum of the credits `⌊s · dᵢ / 2^64⌋` is
    below `2^64`; they end on that pending claim and on the checkpoint `c + Σ dᵢ`. Otherwise one
    call refuses with `Overflow`. -/
theorem checkpointPath_eq (s : Nat) (ds : List Nat) {p : Nat} (c : Nat) (hp : p < 2 ^ 64) :
    checkpointPath s p c ds =
      if (∀ d ∈ ds, s * d < 2 ^ 128) ∧ p + (ds.map fun d => s * d / 2 ^ 64).sum < 2 ^ 64 then
        .ok (p + (ds.map fun d => s * d / 2 ^ 64).sum, c + ds.sum)
      else .error .overflow := by
  induction ds generalizing p c with
  | nil =>
    rw [checkpointPath]
    split
    · simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    · next hn =>
      exact absurd ⟨(fun x hx => nomatch hx),
        by simp only [List.map_nil, List.sum_nil, Nat.add_zero]; omega⟩ hn
  | cons d ds ih =>
    rw [checkpointPath, checkpointFees_advance]
    by_cases h : s * d < 2 ^ 128 ∧ p + s * d / 2 ^ 64 < 2 ^ 64
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      show checkpointPath s (p + s * d / 2 ^ 64) (c + d) ds = _
      rw [ih (c + d) h.2]
      split
      · next hA =>
        split
        · simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
        · next hB =>
          refine absurd ⟨List.forall_mem_cons.mpr ⟨h.1, hA.1⟩, ?_⟩ hB
          have := hA.2
          simp only [List.map_cons, List.sum_cons]
          omega
      · next hA =>
        split
        · next hB =>
          refine absurd ⟨fun x hx => hB.1 x (List.mem_cons_of_mem d hx), ?_⟩ hA
          have := hB.2
          simp only [List.map_cons, List.sum_cons] at this
          omega
        · rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      show Except.error PoolError.overflow = _
      split
      · next hB =>
        refine absurd ⟨hB.1 d (List.mem_cons_self ..), ?_⟩ h
        have := hB.2
        simp only [List.map_cons, List.sum_cons] at this
        omega
      · rfl

/-- The product of the shares by the whole advance, split along the advances: `2^64` times the
    sum of the credits `⌊s · dᵢ / 2^64⌋` plus the sum of the fractional parts
    `(s · dᵢ) mod 2^64`. -/
theorem shares_mul_sum_split (s : Nat) (ds : List Nat) :
    s * ds.sum = 2 ^ 64 * (ds.map fun d => s * d / 2 ^ 64).sum +
      (ds.map fun d => s * d % 2 ^ 64).sum := by
  induction ds with
  | nil => simp only [List.sum_nil, List.map_nil, Nat.mul_zero, Nat.add_zero]
  | cons d ds ih =>
    simp only [List.sum_cons, List.map_cons, Nat.mul_add, ih]
    have := Nat.div_add_mod (s * d) (2 ^ 64)
    generalize s * d = x at *
    omega

/-- The credit of one checkpoint over the whole advance is the sum of the credits of the
    successive checkpoints plus `⌊Σ ((s · dᵢ) mod 2^64) / 2^64⌋`. -/
theorem credit_sum_add_dust (s : Nat) (ds : List Nat) :
    s * ds.sum / 2 ^ 64 = (ds.map fun d => s * d / 2 ^ 64).sum +
      (ds.map fun d => s * d % 2 ^ 64).sum / 2 ^ 64 := by
  rw [shares_mul_sum_split]
  omega

/-- The difference `⌊Σ ((s · dᵢ) mod 2^64) / 2^64⌋` over `k ≥ 1` advances is at most `k − 1`
    atoms. -/
theorem dust_le_length_sub_one (s : Nat) {ds : List Nat} (hk : ds ≠ []) :
    (ds.map fun d => s * d % 2 ^ 64).sum / 2 ^ 64 ≤ ds.length - 1 := by
  have key : ∀ xs : List Nat,
      (xs.map fun d => s * d % 2 ^ 64).sum + xs.length ≤ xs.length * 2 ^ 64 := by
    intro xs
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := Nat.mod_lt (s * x) (Nat.two_pow_pos 64)
      generalize s * x % 2 ^ 64 = r at *
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have h1 := key ds
  have h2 : 1 ≤ ds.length := by
    cases ds with
    | nil => exact absurd rfl hk
    | cons _ _ => simp only [List.length_cons]; omega
  omega

/-- Successive checkpoints of a position whose shares stay `s`, over `k ≥ 1` accumulator
    advances `d₁ … d_k` from a pending claim `p < 2^64` and the checkpoint `c`, against one
    checkpoint at `c + Σ dᵢ`, on every input:
    - the credit of the one checkpoint is the sum of the successive credits `⌊s · dᵢ / 2^64⌋`
      plus `⌊Σ ((s · dᵢ) mod 2^64) / 2^64⌋`, which is between 0 and `k − 1` atoms: the
      successive checkpoints credit at most what the one checkpoint credits;
    - the successive checkpoints all succeed exactly when every `s · dᵢ < 2^128` and `p` plus the
      sum of their credits is below `2^64` (`checkpointPath_eq`);
    - the one checkpoint succeeds exactly when `s · Σ dᵢ < 2^128` and `p` plus its credit is
      below `2^64` (`checkpointFees_advance`). When it succeeds, the successive checkpoints
      succeed too (`path_ok_of_one_ok`); the converse fails: the one checkpoint can refuse with
      `Overflow` where the successive ones succeed (`one_refuses_where_path_accepts`).
    The engine does not store the fractional part of a credit: the position keeps the floored
    claim and its checkpoint moves to the accumulator (pool.rs:111–113), so the difference is
    credited to no position by these calls. The accumulator is an argument of the engine
    function; where the pool's fee atoms of the difference stay is not stated by the engine.
    Witnesses: `checkpoint_two_halves`, `checkpoint_five_halves`. -/
theorem checkpoint_path_vs_one (s : Nat) {p : Nat} (c : Nat) {ds : List Nat} (hp : p < 2 ^ 64)
    (hk : ds ≠ []) :
    s * ds.sum / 2 ^ 64 = (ds.map fun d => s * d / 2 ^ 64).sum +
        (ds.map fun d => s * d % 2 ^ 64).sum / 2 ^ 64 ∧
      (ds.map fun d => s * d % 2 ^ 64).sum / 2 ^ 64 ≤ ds.length - 1 ∧
      checkpointPath s p c ds =
        (if (∀ d ∈ ds, s * d < 2 ^ 128) ∧ p + (ds.map fun d => s * d / 2 ^ 64).sum < 2 ^ 64 then
          .ok (p + (ds.map fun d => s * d / 2 ^ 64).sum, c + ds.sum)
        else .error .overflow) ∧
      checkpointFees s p c (c + ds.sum) =
        (if s * ds.sum < 2 ^ 128 ∧ p + s * ds.sum / 2 ^ 64 < 2 ^ 64 then
          (.ok (p + s * ds.sum / 2 ^ 64), c + ds.sum, p + s * ds.sum / 2 ^ 64)
        else (.error .overflow, c, p)) :=
  ⟨credit_sum_add_dust s ds, dust_le_length_sub_one s hk, checkpointPath_eq s ds c hp,
    checkpointFees_advance s p c ds.sum⟩

/-- When the one checkpoint over the whole advance succeeds with the claim `v`, the successive
    checkpoints succeed, end on the checkpoint `c + Σ dᵢ`, and `v` is their pending claim plus
    `⌊Σ ((s · dᵢ) mod 2^64) / 2^64⌋`. -/
theorem path_ok_of_one_ok {s p c v : Nat} {ds : List Nat} (hp : p < 2 ^ 64)
    (h : (checkpointFees s p c (c + ds.sum)).1 = .ok v) :
    checkpointPath s p c ds = .ok (p + (ds.map fun d => s * d / 2 ^ 64).sum, c + ds.sum) ∧
      v = p + (ds.map fun d => s * d / 2 ^ 64).sum +
        (ds.map fun d => s * d % 2 ^ 64).sum / 2 ^ 64 := by
  rw [checkpointFees_advance] at h
  have hsplit := credit_sum_add_dust s ds
  split at h
  · next hc =>
    have hv : p + s * ds.sum / 2 ^ 64 = v := Except.ok.inj h
    have hall : ∀ d ∈ ds, s * d < 2 ^ 128 := fun d hd => by
      have := Nat.mul_le_mul_left s (advance_le_sum hd)
      omega
    rw [checkpointPath_eq s ds c hp,
      ite_eq_left_of_eq_true _ _ (eq_true ⟨hall, by omega⟩)]
    exact ⟨rfl, by omega⟩
  · cases h

/-- The reading's example, by evaluation of the specification: one share, no pending claim,
    checkpoint 0. Checkpoints at `2^63` then `2^64` credit 0 and 0; one checkpoint at `2^64`
    credits 1. -/
theorem checkpoint_two_halves :
    checkpointFees 1 0 0 (2 ^ 63) = (.ok 0, 2 ^ 63, 0) ∧
      checkpointFees 1 0 (2 ^ 63) (2 ^ 64) = (.ok 0, 2 ^ 64, 0) ∧
      checkpointFees 1 0 0 (2 ^ 64) = (.ok 1, 2 ^ 64, 1) :=
  ⟨rfl, rfl, rfl⟩

/-- Five checkpoints of one share, each over half a unit (`2^63`), credit 0 each, where one
    checkpoint over the whole advance credits 2 (`⌊5 · 2^63 / 2^64⌋`, within the bound `k − 1 = 4`
    of `checkpoint_path_vs_one`, whose hypotheses hold here). -/
theorem checkpoint_five_halves :
    checkpointPath 1 0 0 [2 ^ 63, 2 ^ 63, 2 ^ 63, 2 ^ 63, 2 ^ 63] = .ok (0, 5 * 2 ^ 63) ∧
      checkpointFees 1 0 0 (5 * 2 ^ 63) = (.ok 2, 5 * 2 ^ 63, 2) :=
  ⟨rfl, rfl⟩

/-- The one checkpoint can refuse where the successive checkpoints succeed, by evaluation: from
    the pending claim `2^64 − 1`, two half-unit checkpoints of one share credit 0 and succeed, and
    one checkpoint at `2^64` credits 1 and refuses (the sum leaves `u64`); with `2^64 − 1`
    shares, checkpoints over `2^63`, `2^63` and 2 succeed, and one checkpoint over `2^64 + 2`
    refuses (the product reaches `2^128`). -/
theorem one_refuses_where_path_accepts :
    checkpointPath 1 (2 ^ 64 - 1) 0 [2 ^ 63, 2 ^ 63] = .ok (2 ^ 64 - 1, 2 ^ 64) ∧
      checkpointFees 1 (2 ^ 64 - 1) 0 (2 ^ 64) = (.error .overflow, 0, 2 ^ 64 - 1) ∧
      checkpointPath (2 ^ 64 - 1) 0 0 [2 ^ 63, 2 ^ 63, 2] = .ok (2 ^ 64 - 1, 2 ^ 64 + 2) ∧
      checkpointFees (2 ^ 64 - 1) 0 0 (2 ^ 64 + 2) = (.error .overflow, 0, 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

end Headline.Pool
