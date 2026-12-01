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
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Pool
open Interface.Pool RealSpec.PoolM RealSpec.PoolFeeM RealSpec.PoolCountM

variable {m : Model}

/-- An `Except` whose `mapError` is `.ok w` is `.ok w`. -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {w : α}
    (h : x.mapError f = .ok w) : x = .ok w := by
  cases x with
  | error e => cases h
  | ok v => cases h; rfl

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

end Headline.Pool
