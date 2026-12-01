/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of `decode_pool_v2_unresolved_lp_position_count` (module copy)

Module copy of the hand specification `Spec/PoolCount.lean`
(`decode_pool_v2_unresolved_lp_position_count`, `accounting/pool.rs`),
for the Lean `module` proofs: the same declarations word for word, in the namespace
`RealSpec.PoolCountM`.

A hand-written model: `Interface.Pool` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.PoolCountM

/-- The little-endian value of a byte list: the first byte is the least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- `POOL_V2_UNRESOLVED_LP_POSITION_COUNT_MAX` (pool.rs:80). -/
def COUNT_MAX : Nat := 2 ^ 48 - 1

/-- `decode_pool_v2_unresolved_lp_position_count` (pool.rs:118): the little-endian value of the
    bytes, refused (`PoolV2Invalid`, here `.error ()`) above `COUNT_MAX`. -/
def decodeCount (raw : List Nat) : Except Unit Nat :=
  if COUNT_MAX < leValue raw then .error () else .ok (leValue raw)

/-- A list of bytes has a little-endian value below `256 ^ length`. -/
theorem leValue_lt (raw : List Nat) (h : ∀ b ∈ raw, b < 256) :
    leValue raw < 256 ^ raw.length := by
  induction raw with
  | nil => simp [leValue]
  | cons b bs ih =>
    have hb : b < 256 := h b (List.mem_cons_self ..)
    have hv : leValue bs < 256 ^ bs.length := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have h1 : leValue bs + 1 ≤ 256 ^ bs.length := hv
    have h2 : 256 * (leValue bs + 1) ≤ 256 * 256 ^ bs.length := Nat.mul_le_mul_left _ h1
    simp only [leValue, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ bs.length) 256]
    omega

set_option linter.deprecated false in
/-- Six bytes are never refused: the decoded count is their little-endian value. -/
theorem decodeCount_six (raw : List Nat) (hlen : raw.length = 6) (h : ∀ b ∈ raw, b < 256) :
    decodeCount raw = .ok (leValue raw) := by
  have hlt := leValue_lt raw h
  rw [hlen] at hlt
  have hmax : COUNT_MAX + 1 = 256 ^ 6 := by rfl
  unfold decodeCount
  rw [if_neg (by omega)]

end RealSpec.PoolCountM
