/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.MarginCodec
public import Props.MarginCodec

/-!
# Headline theorems on the extracted codec of the margin account `MarketMarginVNext`

Headline theorems on the extracted codec of the margin account `MarketMarginVNext` (program
candidate edba36ea), from `Interface.MarginCodec`, the specification `Spec/MarginCodecM.lean`
and its properties `Props/MarginCodec.lean`.

Rust source: `state/accounts.rs` under `programs/engine/src` at commit edba36ea, as
`Interface.MarginCodec` gives it.

The theorems take the `Refines` statements of `Interface.MarginCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.MarginCodec
open Interface.MarginCodec RealSpec.MarginCodecM Spec.ByteLayoutM Props.ByteLayoutM

variable {m : Model}

theorem u8_map_inj : ∀ (l1 l2 : List Std.U8), l1.map (·.val) = l2.map (·.val) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, u8_map_inj l1 l2 h.2]

theorem u8_bytes (L : List Std.U8) : Bytes (L.map (·.val)) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact y.hBounds

/-! ## Round trips -/

/-- When `encode` returns the bytes `out`, `decode` of a slice holding those bytes returns the
    same account. -/
theorem decode_encode (h : Refines m) {a : m.Account} {out : Array Std.U8 256#usize}
    (hx : m.encode a = ok (.Ok out)) (input : Slice Std.U8) (hin : input.val = out.val) :
    m.decode input = ok (.Ok a) := by
  have hs : encode (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode a) hx
  have hd : decode (input.val.map (·.val)) = .ok (m.view a) := by
    rw [hin]; exact RealSpec.MarginCodecM.decode_encode (m.view a) (h.view_shaped a) _ hs
  obtain ⟨a', ha', hv⟩ := Interface.Refines.spec_ok (h.decode input) hd
  rw [ha', h.view_inj a' a hv]

/-- When `decode` returns an account, `encode` of that account returns the bytes that were
    decoded: every byte of the account is read or checked, none is ignored. -/
theorem encode_decode (h : Refines m) {input : Slice Std.U8} {a : m.Account}
    (hx : m.decode input = ok (.Ok a)) :
    ∃ out : Array Std.U8 256#usize, m.encode a = ok (.Ok out) ∧ out.val = input.val := by
  have hs : decode (input.val.map (·.val)) = .ok (m.view a) :=
    Interface.Refines.ok_spec (h.decode input) hx
  have he := RealSpec.MarginCodecM.encode_decode _ (u8_bytes input.val) _ hs
  obtain ⟨out, ho, hov⟩ := Interface.Refines.spec_ok (h.encode a) he
  exact ⟨out, ho, u8_map_inj _ _ hov⟩

/-! ## What `decode` accepts and refuses -/

/-- `decode` returns an account exactly on the bytes that pass `LayoutOk` (256 bytes, the magic,
    version 1, bytes 11..16 and 255 zero, an incident flag of 0 or 1, a status below 8) and whose
    fields pass `validate`. -/
theorem decode_accepts_iff (h : Refines m) (input : Slice Std.U8) :
    (∃ a, m.decode input = ok (.Ok a)) ↔
      LayoutOk (input.val.map (·.val)) ∧ validate (fields (input.val.map (·.val))) = .ok () := by
  constructor
  · rintro ⟨a, ha⟩
    have hs : decode (input.val.map (·.val)) = .ok (m.view a) :=
      Interface.Refines.ok_spec (h.decode input) ha
    obtain ⟨hL, hv, -⟩ := (decode_ok_iff _ _).mp hs
    exact ⟨hL, hv⟩
  · rintro ⟨hL, hv⟩
    obtain ⟨a, ha, -⟩ :=
      Interface.Refines.spec_ok (h.decode input) ((decode_ok_iff _ _).mpr ⟨hL, hv, rfl⟩)
    exact ⟨a, ha⟩

/-- The account `decode` returns reads as the fields at the offsets of `layout`. -/
theorem decode_fields (h : Refines m) {input : Slice Std.U8} {a : m.Account}
    (hx : m.decode input = ok (.Ok a)) : m.view a = fields (input.val.map (·.val)) := by
  have hs : decode (input.val.map (·.val)) = .ok (m.view a) :=
    Interface.Refines.ok_spec (h.decode input) hx
  exact ((decode_ok_iff _ _).mp hs).2.2

/-- Every refusal of `decode`: `InvalidAccountData` on bytes that fail `LayoutOk`; on bytes that
    pass it, the refusal of `validate` on the fields, `InvalidAccountData` or
    `ArithmeticOverflow`. -/
theorem decode_refusal (h : Refines m) {input : Slice Std.U8} {e : m.E}
    (hx : m.decode input = ok (.Err e)) :
    (¬ LayoutOk (input.val.map (·.val)) ∧ m.code e = IAD) ∨
      (LayoutOk (input.val.map (·.val)) ∧
        validate (fields (input.val.map (·.val))) = .error (m.code e) ∧
        (m.code e = IAD ∨ m.code e = OVF)) := by
  have hs : decode (input.val.map (·.val)) = .error (m.code e) :=
    Interface.Refines.err_spec (h.decode input) hx
  by_cases hL : LayoutOk (input.val.map (·.val))
  · right
    unfold decode at hs
    rw [if_pos hL] at hs
    split at hs
    · cases hs
    · rename_i c hc
      cases hs
      exact ⟨hL, hc, validate_error _ _ hc⟩
  · left
    rw [decode_refuses_layout _ hL] at hs
    exact ⟨hL, (Except.error.inj hs).symm⟩

/-! ## What `encode` returns -/

/-- `encode` returns bytes exactly on the accounts that `validate_intrinsic` accepts. -/
theorem encode_returns_iff (h : Refines m) (a : m.Account) :
    (∃ out, m.encode a = ok (.Ok out)) ↔ (∃ u, m.validate_intrinsic a = ok (.Ok u)) := by
  constructor
  · rintro ⟨out, ho⟩
    have hs : encode (m.view a) = .ok (out.val.map (·.val)) :=
      Interface.Refines.ok_spec (h.encode a) ho
    obtain ⟨hv, -⟩ := (encode_ok_iff _ _).mp hs
    obtain ⟨u, hu, -⟩ := Interface.Refines.spec_ok (h.validate_intrinsic a) hv
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    have hv : validate (m.view a) = .ok () := Interface.Refines.ok_spec (h.validate_intrinsic a) hu
    obtain ⟨out, ho, -⟩ :=
      Interface.Refines.spec_ok (h.encode a) ((encode_ok_iff _ _).mpr ⟨hv, rfl⟩)
    exact ⟨out, ho⟩

/-- The bytes `encode` returns are the layout of the account (offsets in `layout`). -/
theorem encode_bytes (h : Refines m) {a : m.Account} {out : Array Std.U8 256#usize}
    (hx : m.encode a = ok (.Ok out)) : out.val.map (·.val) = layout (m.view a) := by
  have hs : encode (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode a) hx
  exact ((encode_ok_iff _ _).mp hs).2

/-- A refusal of `encode` is a refusal of `validate_intrinsic` with the same code. -/
theorem encode_refusal (h : Refines m) {a : m.Account} {e : m.E}
    (hx : m.encode a = ok (.Err e)) :
    ∃ e', m.validate_intrinsic a = ok (.Err e') ∧ m.code e' = m.code e := by
  have hs : encode (m.view a) = .error (m.code e) := Interface.Refines.err_spec (h.encode a) hx
  exact Interface.Refines.spec_err (h.validate_intrinsic a) ((encode_error _ _).mp hs)

/-! ## `validate_intrinsic` and `free_user_atoms_total` -/

/-- What an account that `validate_intrinsic` accepts satisfies: a creator fee share of at most
    2,500 bps; a pending settler reward at most the claims payable; when `Closed`, no seed,
    backing, allocated user atoms, claims payable or recognized atoms; the first-seeded slot and
    time both set or both unset; the incident pair set when the incident is active and unset when
    it is not; seed, allocated user atoms, backing and claims payable below `2^64` together and at
    most the recognized raw atoms. -/
theorem validate_accepts (h : Refines m) {a : m.Account} {u : Unit}
    (hx : m.validate_intrinsic a = ok (.Ok u)) :
    let s := m.view a
    s.creatorFeeBps ≤ 2500 ∧ s.pendingReward ≤ s.claimsPayable ∧
    (s.status = 7 → s.seed = 0 ∧ s.backing = 0 ∧ s.allocatedUser = 0 ∧ s.claimsPayable = 0 ∧
      s.recognized = 0) ∧
    (pairSet s.firstSeededSlot s.firstSeededTs || pairUnset s.firstSeededSlot s.firstSeededTs) ∧
    (s.incidentActive → pairSet s.incidentSlot s.incidentTs) ∧
    (!s.incidentActive → pairUnset s.incidentSlot s.incidentTs) ∧
    nonfree s < 2 ^ 64 ∧ nonfree s ≤ s.recognized :=
  validate_ok _ (Interface.Refines.ok_spec (h.validate_intrinsic a) hx)

/-- `validate_intrinsic` refuses only with `InvalidAccountData` or, when the seed, allocated
    user atoms, backing and claims payable do not fit `u64` together, `ArithmeticOverflow`. -/
theorem validate_refusal (h : Refines m) {a : m.Account} {e : m.E}
    (hx : m.validate_intrinsic a = ok (.Err e)) : m.code e = IAD ∨ m.code e = OVF :=
  validate_error _ _ (Interface.Refines.err_spec (h.validate_intrinsic a) hx)

/-- `free_user_atoms_total` with the vault at `vault`, when it returns `f`: the vault holds at
    least the recognized raw atoms, and `f` plus the seed, allocated user atoms, backing and
    claims payable is exactly the recognized raw atoms (no atom created or lost). -/
theorem free_user_atoms (h : Refines m) {a : m.Account} {vault f : Std.U64}
    (hx : m.free_user_atoms_total a vault = ok (.Ok f)) :
    (m.view a).recognized ≤ vault.val ∧
      f.val + ((m.view a).seed + (m.view a).allocatedUser + (m.view a).backing +
        (m.view a).claimsPayable) = (m.view a).recognized := by
  have hs : freeUserAtoms (m.view a) vault.val = .ok f.val :=
    Interface.Refines.ok_spec (h.free_user_atoms_total a vault) hx
  obtain ⟨h1, -, -, h4⟩ := freeUserAtoms_ok _ _ _ hs
  exact ⟨h1, h4⟩

/-! ## Fields written in place -/

/-- Bytes 176..184 of the bytes `encode` returns hold the recognized raw atoms: writing the 8
    little-endian bytes of `v` there gives the layout of the same account with `v` recognized raw
    atoms, every other byte unchanged. -/
theorem encode_write_recognized (h : Refines m) {a : m.Account} {out : Array Std.U8 256#usize}
    (hx : m.encode a = ok (.Ok out)) (v : Nat) :
    write (out.val.map (·.val)) 176 (le 8 v) = layout { m.view a with recognized := v } := by
  obtain ⟨-, -, ⟨hm, -⟩, -, ⟨hd, -⟩, ⟨hh, -⟩, ⟨hv, -⟩, -⟩ := h.view_shaped a
  rw [encode_bytes h hx]
  exact write_recognized (m.view a) hm hd hh hv v

/-- Bytes 184..192 of the bytes `encode` returns hold the market revision: writing the 8
    little-endian bytes of `v` there gives the layout of the same account at revision `v`. -/
theorem encode_write_revision (h : Refines m) {a : m.Account} {out : Array Std.U8 256#usize}
    (hx : m.encode a = ok (.Ok out)) (v : Nat) :
    write (out.val.map (·.val)) 184 (le 8 v) = layout { m.view a with revision := v } := by
  obtain ⟨-, -, ⟨hm, -⟩, -, ⟨hd, -⟩, ⟨hh, -⟩, ⟨hv, -⟩, -⟩ := h.view_shaped a
  rw [encode_bytes h hx]
  exact write_revision (m.view a) hm hd hh hv v

/-- Byte 9 of the bytes `encode` returns holds the status: writing `x` there gives the layout of
    the same account with status `x`. -/
theorem encode_write_status (h : Refines m) {a : m.Account} {out : Array Std.U8 256#usize}
    (hx : m.encode a = ok (.Ok out)) (x : Nat) :
    write (out.val.map (·.val)) 9 [x] = layout { m.view a with status := x } := by
  obtain ⟨-, -, ⟨hm, -⟩, -, ⟨hd, -⟩, ⟨hh, -⟩, ⟨hv, -⟩, -⟩ := h.view_shaped a
  rw [encode_bytes h hx]
  exact write_status (m.view a) hm hd hh hv x

end Headline.MarginCodec
