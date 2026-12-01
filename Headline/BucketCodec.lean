/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.BucketCodec
public import Props.BucketCodec

/-!
# Headline theorems on the extracted codec of the owner bucket `OwnerBucketTraderVNext`

Headline theorems on the extracted codec of the owner bucket `OwnerBucketTraderVNext` (program
candidate edba36ea), from `Interface.BucketCodec`, the specification `Spec/BucketCodecM.lean`
and its properties `Props/BucketCodec.lean`.

Rust source: `state/accounts.rs` under `programs/engine/src` at commit edba36ea, as
`Interface.BucketCodec` gives it.

The theorems take the `Refines` statements of `Interface.BucketCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.BucketCodec
open Interface.BucketCodec RealSpec.BucketCodecM Spec.ByteLayoutM Props.ByteLayoutM

variable {m : Model}

theorem u8_map_inj : ∀ (l1 l2 : List Std.U8), l1.map (·.val) = l2.map (·.val) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, u8_map_inj l1 l2 h.2]

theorem u64_map_inj : ∀ (l1 l2 : List Std.U64), l1.map (·.val) = l2.map (·.val) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [UScalar.eq_of_val_eq h.1, u64_map_inj l1 l2 h.2]

theorem u8_bytes (L : List Std.U8) : Bytes (L.map (·.val)) := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact y.hBounds

/-- The layout written for the role `r1` fails the checks of `decode` for any other role `r2`
    (byte 9 holds the role). -/
theorem decode_layout_other {mg : List Nat} {r1 : Nat} {s : Bucket} (hL : Lens mg s) {r2 : Nat}
    (hne : r1 ≠ r2) : decode r2 (layout mg r1 s) = .error IAD := by
  unfold decode
  split
  · exact if_neg (fun hk => hne (by have e := hk.2.2.2.1; rwa [bk_9 mg r1 s hL] at e))
  · rfl

/-! ## Round trips -/

/-- When `encode_with_role` returns the bytes `out` for a role, `decode_with_role` of a slice
    holding those bytes with the same role returns the same account. -/
theorem decode_encode (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out))
    (input : Slice Std.U8) (hin : input.val = out.val) :
    m.decode_with_role input role = ok (.Ok a) := by
  have hs : encode role.val (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode_with_role a role) hx
  have hd : decode role.val (input.val.map (·.val)) = .ok (m.view a) := by
    rw [hin]; exact RealSpec.BucketCodecM.decode_encode role.val (m.view a) (h.view_shaped a) _ hs
  obtain ⟨a', ha', hv⟩ := Interface.Refines.spec_ok (h.decode_with_role input role) hd
  rw [ha', h.view_inj a' a hv]

/-- When `decode_with_role` returns an account, `encode_with_role` of that account with the same
    role returns the bytes that were decoded: every byte of the account is read or checked. -/
theorem encode_decode (h : Refines m) {input : Slice Std.U8} {role : Std.U8} {a : m.Account}
    (hx : m.decode_with_role input role = ok (.Ok a)) :
    ∃ out : Array Std.U8 1136#usize, m.encode_with_role a role = ok (.Ok out) ∧
      out.val = input.val := by
  have hs : decode role.val (input.val.map (·.val)) = .ok (m.view a) :=
    Interface.Refines.ok_spec (h.decode_with_role input role) hx
  have he := RealSpec.BucketCodecM.encode_decode _ _ (u8_bytes input.val) _ hs
  obtain ⟨out, ho, hov⟩ := Interface.Refines.spec_ok (h.encode_with_role a role) he
  exact ⟨out, ho, u8_map_inj _ _ hov⟩

/-- `decode` reads back what `encode` writes (trader role). -/
theorem decode_encode_trader (h : Refines m) {a : m.Account} {out : Array Std.U8 1136#usize}
    (hx : m.encode a = ok (.Ok out)) (input : Slice Std.U8) (hin : input.val = out.val) :
    m.decode input = ok (.Ok a) := by
  have hs : encode 1 (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode a) hx
  have hd : decode 1 (input.val.map (·.val)) = .ok (m.view a) := by
    rw [hin]; exact RealSpec.BucketCodecM.decode_encode 1 (m.view a) (h.view_shaped a) _ hs
  obtain ⟨a', ha', hv⟩ := Interface.Refines.spec_ok (h.decode input) hd
  rw [ha', h.view_inj a' a hv]

/-- `decode_cross` reads back what `encode_cross` writes (cross role). -/
theorem decode_encode_cross (h : Refines m) {a : m.Account} {out : Array Std.U8 1136#usize}
    (hx : m.encode_cross a = ok (.Ok out)) (input : Slice Std.U8) (hin : input.val = out.val) :
    m.decode_cross input = ok (.Ok a) := by
  have hs : encode 2 (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode_cross a) hx
  have hd : decode 2 (input.val.map (·.val)) = .ok (m.view a) := by
    rw [hin]; exact RealSpec.BucketCodecM.decode_encode 2 (m.view a) (h.view_shaped a) _ hs
  obtain ⟨a', ha', hv⟩ := Interface.Refines.spec_ok (h.decode_cross input) hd
  rw [ha', h.view_inj a' a hv]

/-! ## Roles kept apart -/

/-- The bytes `encode_with_role` returns for one role are refused by `decode_with_role` with any
    other role, with `InvalidAccountData`. -/
theorem decode_other_role (h : Refines m) {a : m.Account} {r1 : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a r1 = ok (.Ok out))
    (input : Slice Std.U8) (hin : input.val = out.val) (r2 : Std.U8) (hne : r1.val ≠ r2.val) :
    ∃ e, m.decode_with_role input r2 = ok (.Err e) ∧ m.code e = IAD := by
  have hs : encode r1.val (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode_with_role a r1) hx
  obtain ⟨-, mg, hm, hb⟩ := (encode_ok_iff _ _ _).mp hs
  have hL := shaped_lens (h.view_shaped a) (magicOf_some hm).1
  have hd : decode r2.val (input.val.map (·.val)) = .error IAD := by
    rw [hin, hb]; exact decode_layout_other hL hne
  exact Interface.Refines.spec_err (h.decode_with_role input r2) hd

/-- The bytes of a trader bucket (`encode`) are refused by `decode_cross` with
    `InvalidAccountData`. -/
theorem decode_cross_refuses_trader (h : Refines m) {a : m.Account}
    {out : Array Std.U8 1136#usize} (hx : m.encode a = ok (.Ok out)) (input : Slice Std.U8)
    (hin : input.val = out.val) : ∃ e, m.decode_cross input = ok (.Err e) ∧ m.code e = IAD := by
  have hs : encode 1 (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode a) hx
  obtain ⟨-, mg, hm, hb⟩ := (encode_ok_iff _ _ _).mp hs
  have hL := shaped_lens (h.view_shaped a) (magicOf_some hm).1
  have hd : decode 2 (input.val.map (·.val)) = .error IAD := by
    rw [hin, hb]; exact decode_layout_other hL (by decide)
  exact Interface.Refines.spec_err (h.decode_cross input) hd

/-- The bytes of a cross bucket (`encode_cross`) are refused by `decode` with
    `InvalidAccountData`. -/
theorem decode_refuses_cross (h : Refines m) {a : m.Account} {out : Array Std.U8 1136#usize}
    (hx : m.encode_cross a = ok (.Ok out)) (input : Slice Std.U8) (hin : input.val = out.val) :
    ∃ e, m.decode input = ok (.Err e) ∧ m.code e = IAD := by
  have hs : encode 2 (m.view a) = .ok (out.val.map (·.val)) :=
    Interface.Refines.ok_spec (h.encode_cross a) hx
  obtain ⟨-, mg, hm, hb⟩ := (encode_ok_iff _ _ _).mp hs
  have hL := shaped_lens (h.view_shaped a) (magicOf_some hm).1
  have hd : decode 1 (input.val.map (·.val)) = .error IAD := by
    rw [hin, hb]; exact decode_layout_other hL (by decide)
  exact Interface.Refines.spec_err (h.decode input) hd

/-! ## What `decode_with_role` accepts and refuses -/

/-- `decode_with_role` returns an account exactly on a role 1 or 2 and bytes that pass
    `LayoutOk` for the magic of the role: 1,136 bytes, the magic, version 1, the role at byte 9,
    bytes 11..16, 201..208, 1026..1032 and 1104..1136 zero, an open unsettled count of at most 1,
    both cursors below 50 and each equal to its maturity slot modulo 50. -/
theorem decode_accepts_iff (h : Refines m) (input : Slice Std.U8) (role : Std.U8) :
    (∃ a, m.decode_with_role input role = ok (.Ok a)) ↔
      ∃ mg, magicOf role.val = some mg ∧ LayoutOk mg role.val (input.val.map (·.val)) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨mg, hm, hL, -⟩ :=
      (decode_ok_iff _ _ _).mp (Interface.Refines.ok_spec (h.decode_with_role input role) ha)
    exact ⟨mg, hm, hL⟩
  · rintro ⟨mg, hm, hL⟩
    obtain ⟨a, ha, -⟩ := Interface.Refines.spec_ok (h.decode_with_role input role)
      ((decode_ok_iff _ _ _).mpr ⟨mg, hm, hL, rfl⟩)
    exact ⟨a, ha⟩

/-- `decode` returns an account exactly on bytes that pass `LayoutOk` with the trader magic
    `bkttrv16` and role 1. -/
theorem decode_trader_accepts_iff (h : Refines m) (input : Slice Std.U8) :
    (∃ a, m.decode input = ok (.Ok a)) ↔ LayoutOk TRADER_MAGIC 1 (input.val.map (·.val)) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨mg, hm, hL, -⟩ :=
      (decode_ok_iff _ _ _).mp (Interface.Refines.ok_spec (h.decode input) ha)
    rwa [← Option.some.inj (show some TRADER_MAGIC = some mg from hm)] at hL
  · intro hL
    obtain ⟨a, ha, -⟩ := Interface.Refines.spec_ok (h.decode input)
      ((decode_ok_iff _ _ _).mpr ⟨TRADER_MAGIC, rfl, hL, rfl⟩)
    exact ⟨a, ha⟩

/-- `decode_cross` returns an account exactly on bytes that pass `LayoutOk` with the cross magic
    `bktcrv16` and role 2. -/
theorem decode_cross_accepts_iff (h : Refines m) (input : Slice Std.U8) :
    (∃ a, m.decode_cross input = ok (.Ok a)) ↔
      LayoutOk CROSS_MAGIC 2 (input.val.map (·.val)) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨mg, hm, hL, -⟩ :=
      (decode_ok_iff _ _ _).mp (Interface.Refines.ok_spec (h.decode_cross input) ha)
    rwa [← Option.some.inj (show some CROSS_MAGIC = some mg from hm)] at hL
  · intro hL
    obtain ⟨a, ha, -⟩ := Interface.Refines.spec_ok (h.decode_cross input)
      ((decode_ok_iff _ _ _).mpr ⟨CROSS_MAGIC, rfl, hL, rfl⟩)
    exact ⟨a, ha⟩

/-- The account `decode_with_role` returns reads as the fields at the offsets of `layout`. -/
theorem decode_fields (h : Refines m) {input : Slice Std.U8} {role : Std.U8} {a : m.Account}
    (hx : m.decode_with_role input role = ok (.Ok a)) :
    m.view a = fields (input.val.map (·.val)) := by
  obtain ⟨-, -, -, e⟩ :=
    (decode_ok_iff _ _ _).mp (Interface.Refines.ok_spec (h.decode_with_role input role) hx)
  exact e

/-- An account that `decode_with_role` returns passes `Valid`: at most one open unsettled
    position, both cursors below 50, each equal to its maturity slot modulo 50. -/
theorem decode_valid (h : Refines m) {input : Slice Std.U8} {role : Std.U8} {a : m.Account}
    (hx : m.decode_with_role input role = ok (.Ok a)) : Valid (m.view a) :=
  (decode_shaped _ _ (u8_bytes input.val) _
    (Interface.Refines.ok_spec (h.decode_with_role input role) hx)).2

/-- Every refusal of `decode_with_role` is `InvalidAccountData`. -/
theorem decode_refusal (h : Refines m) {input : Slice Std.U8} {role : Std.U8} {e : m.E}
    (hx : m.decode_with_role input role = ok (.Err e)) : m.code e = IAD :=
  decode_error _ _ _ (Interface.Refines.err_spec (h.decode_with_role input role) hx)

/-! ## What `encode_with_role` returns -/

/-- `encode_with_role` returns bytes exactly on an account that passes `Valid` and a role 1 or
    2. -/
theorem encode_returns_iff (h : Refines m) (a : m.Account) (role : Std.U8) :
    (∃ out, m.encode_with_role a role = ok (.Ok out)) ↔
      Valid (m.view a) ∧ (role.val = 1 ∨ role.val = 2) := by
  constructor
  · rintro ⟨out, ho⟩
    obtain ⟨hv, mg, hm, -⟩ :=
      (encode_ok_iff _ _ _).mp (Interface.Refines.ok_spec (h.encode_with_role a role) ho)
    exact ⟨hv, (magicOf_some hm).2.2⟩
  · rintro ⟨hv, hr⟩
    have hm : ∃ mg, magicOf role.val = some mg := by
      rcases hr with hr | hr <;> rw [hr] <;> exact ⟨_, rfl⟩
    obtain ⟨mg, hm⟩ := hm
    obtain ⟨out, ho, -⟩ := Interface.Refines.spec_ok (h.encode_with_role a role)
      ((encode_ok_iff _ _ _).mpr ⟨hv, mg, hm, rfl⟩)
    exact ⟨out, ho⟩

/-- The bytes `encode_with_role` returns are the layout of the account with the magic of the
    role (offsets in `layout`). -/
theorem encode_bytes (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out)) :
    ∃ mg, magicOf role.val = some mg ∧
      out.val.map (·.val) = layout mg role.val (m.view a) := by
  obtain ⟨-, mg, hm, hb⟩ :=
    (encode_ok_iff _ _ _).mp (Interface.Refines.ok_spec (h.encode_with_role a role) hx)
  exact ⟨mg, hm, hb⟩

/-- Every refusal of `encode_with_role` is `InvalidAccountData`. -/
theorem encode_refusal (h : Refines m) {a : m.Account} {role : Std.U8} {e : m.E}
    (hx : m.encode_with_role a role = ok (.Err e)) : m.code e = IAD :=
  encode_error _ _ _ (Interface.Refines.err_spec (h.encode_with_role a role) hx)

/-! ## Fields written in place -/

/-- Bytes 1048..1056 of the bytes `encode_with_role` returns hold the bucket revision: writing the
    8 little-endian bytes of `v` there gives the layout of the same account at revision `v`,
    every other byte unchanged. -/
theorem encode_write_revision (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out)) (v : Nat) :
    ∃ mg, magicOf role.val = some mg ∧
      write (out.val.map (·.val)) 1048 (le 8 v) =
        layout mg role.val { m.view a with revision := v } := by
  obtain ⟨mg, hm, hb⟩ := encode_bytes h hx
  refine ⟨mg, hm, ?_⟩
  rw [hb]
  exact write_revision mg role.val (m.view a)
    (shaped_lens (h.view_shaped a) (magicOf_some hm).1) v

/-- Bytes 184..192 hold the free atoms: writing the 8 little-endian bytes of `v` there gives the
    layout of the same account with `v` free atoms. -/
theorem encode_write_free (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out)) (v : Nat) :
    ∃ mg, magicOf role.val = some mg ∧
      write (out.val.map (·.val)) 184 (le 8 v) =
        layout mg role.val { m.view a with free := v } := by
  obtain ⟨mg, hm, hb⟩ := encode_bytes h hx
  refine ⟨mg, hm, ?_⟩
  rw [hb]
  exact write_free mg role.val (m.view a)
    (shaped_lens (h.view_shaped a) (magicOf_some hm).1) v

/-- Bytes 192..200 hold the allocated atoms: writing the 8 little-endian bytes of `v` there gives
    the layout of the same account with `v` allocated atoms. -/
theorem encode_write_allocated (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out)) (v : Nat) :
    ∃ mg, magicOf role.val = some mg ∧
      write (out.val.map (·.val)) 192 (le 8 v) =
        layout mg role.val { m.view a with allocated := v } := by
  obtain ⟨mg, hm, hb⟩ := encode_bytes h hx
  refine ⟨mg, hm, ?_⟩
  rw [hb]
  exact write_allocated mg role.val (m.view a)
    (shaped_lens (h.view_shaped a) (magicOf_some hm).1) v

/-- Bytes that are the layout, for the magic of a role, of a bucket with the values an account can
    hold and passing `Valid` are decoded with that role as an account that reads as that bucket. -/
theorem decode_of_layout (h : Refines m) {role : Std.U8} {mg : List Nat}
    (hm : magicOf role.val = some mg) {s : Bucket} (hs : Shaped s) (hv : Valid s)
    (input : Slice Std.U8) (hin : input.val.map (·.val) = layout mg role.val s) :
    ∃ a', m.decode_with_role input role = ok (.Ok a') ∧ m.view a' = s := by
  have hd : decode role.val (input.val.map (·.val)) = .ok s := by
    rw [hin]
    exact RealSpec.BucketCodecM.decode_encode role.val s hs _
      ((encode_ok_iff _ _ _).mpr ⟨hv, mg, hm, rfl⟩)
  exact Interface.Refines.spec_ok (h.decode_with_role input role) hd

/-- After the revision `v < 2^64` is written in place at bytes 1048..1056 of the bytes
    `encode_with_role` returns, `decode_with_role` with the same role reads the same account at
    revision `v`. -/
theorem decode_written_revision (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out)) {v : Nat}
    (hv : v < 2 ^ 64) (input : Slice Std.U8)
    (hin : input.val.map (·.val) = write (out.val.map (·.val)) 1048 (le 8 v)) :
    ∃ a', m.decode_with_role input role = ok (.Ok a') ∧
      m.view a' = { m.view a with revision := v } := by
  obtain ⟨mg, hm, hw⟩ := encode_write_revision h hx v
  have hval : Valid (m.view a) := ((encode_returns_iff h a role).mp ⟨out, hx⟩).1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, -, s20,
    s21, s22⟩ := h.view_shaped a
  exact decode_of_layout h hm (s := { m.view a with revision := v })
    ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, hv, s20,
      s21, s22⟩ hval input (hin.trans hw)

/-- After the free atoms `v < 2^64` are written in place at bytes 184..192, `decode_with_role`
    with the same role reads the same account with `v` free atoms. -/
theorem decode_written_free (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out)) {v : Nat}
    (hv : v < 2 ^ 64) (input : Slice Std.U8)
    (hin : input.val.map (·.val) = write (out.val.map (·.val)) 184 (le 8 v)) :
    ∃ a', m.decode_with_role input role = ok (.Ok a') ∧
      m.view a' = { m.view a with free := v } := by
  obtain ⟨mg, hm, hw⟩ := encode_write_free h hx v
  have hval : Valid (m.view a) := ((encode_returns_iff h a role).mp ⟨out, hx⟩).1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, -, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22⟩ := h.view_shaped a
  exact decode_of_layout h hm (s := { m.view a with free := v })
    ⟨s1, s2, s3, s4, s5, s6, s7, hv, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20,
      s21, s22⟩ hval input (hin.trans hw)

/-- After the allocated atoms `v < 2^64` are written in place at bytes 192..200,
    `decode_with_role` with the same role reads the same account with `v` allocated atoms. -/
theorem decode_written_allocated (h : Refines m) {a : m.Account} {role : Std.U8}
    {out : Array Std.U8 1136#usize} (hx : m.encode_with_role a role = ok (.Ok out)) {v : Nat}
    (hv : v < 2 ^ 64) (input : Slice Std.U8)
    (hin : input.val.map (·.val) = write (out.val.map (·.val)) 192 (le 8 v)) :
    ∃ a', m.decode_with_role input role = ok (.Ok a') ∧
      m.view a' = { m.view a with allocated := v } := by
  obtain ⟨mg, hm, hw⟩ := encode_write_allocated h hx v
  have hval : Valid (m.view a) := ((encode_returns_iff h a role).mp ⟨out, hx⟩).1
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, -, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22⟩ := h.view_shaped a
  exact decode_of_layout h hm (s := { m.view a with allocated := v })
    ⟨s1, s2, s3, s4, s5, s6, s7, s8, hv, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20,
      s21, s22⟩ hval input (hin.trans hw)

/-! ## The rings -/

/-- `read_u64_array` at the offset where `write_u64_array` wrote a ring returns that ring. -/
theorem ring_read_write (h : Refines m) {out out' : Slice Std.U8} {off : Std.Usize}
    {vs : Array Std.U64 50#usize} (hfit : off.val + 400 ≤ out.val.length)
    (hx : m.write_u64_array out off vs = ok (.Ok (), out')) :
    m.read_u64_array out' off = ok (.Ok vs) := by
  obtain ⟨o, ho, hw⟩ := h.write_u64_array out off vs hfit
  have e : o = out' := by
    rw [ho, Result.ok.injEq, Prod.mk.injEq] at hx
    exact hx.2
  rw [← e]
  have h50 : vs.val.length = 50 := vs.property
  have hrl : (RealSpec.BucketCodecM.ring (vs.val.map (·.val))).length = 400 := by
    rw [ring_length, List.length_map, h50]
  have hle : off.val + (RealSpec.BucketCodecM.ring (vs.val.map (·.val))).length ≤
      (out.val.map (·.val)).length := by
    rw [hrl, List.length_map]; exact hfit
  have hlen : off.val + 400 ≤ o.val.length := by
    have hl := congrArg List.length hw
    rw [List.length_map, write_length _ _ _ hle, List.length_map] at hl
    omega
  obtain ⟨a, ha, hv⟩ := h.read_u64_array o off hlen
  rw [ha]
  have hb : bytes (o.val.map (·.val)) off.val (off.val + 400) =
      RealSpec.BucketCodecM.ring (vs.val.map (·.val)) := by
    rw [hw]
    have hs := bytes_write_same (out.val.map (·.val)) off.val _ hle
    rw [hrl] at hs
    exact hs
  have hc : chunks 50 (RealSpec.BucketCodecM.ring (vs.val.map (·.val))) = vs.val.map (·.val) := by
    have hr := chunks_ring (vs.val.map (·.val)) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact y.hBounds)
    rw [List.length_map, h50] at hr
    exact hr
  rw [hb, hc] at hv
  rw [Aeneas.Std.Array.ext a vs (u64_map_inj _ _ hv)]

/-- `read_u64_array` returns a ring exactly when its 400 bytes fit inside the slice. -/
theorem read_u64_array_ok_iff (h : Refines m) (input : Slice Std.U8) (off : Std.Usize) :
    (∃ a, m.read_u64_array input off = ok (.Ok a)) ↔ off.val + 400 ≤ input.val.length := by
  constructor
  · rintro ⟨a, ha⟩
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨e, he, -⟩ := h.read_u64_array_out input off (by omega)
    rw [ha, Result.ok.injEq] at he
    cases he
  · intro hfit
    obtain ⟨a, ha, -⟩ := h.read_u64_array input off hfit
    exact ⟨a, ha⟩

/-- Every refusal of `read_u64_array` is `InvalidAccountData`, on a slice where the 400 bytes do
    not fit. -/
theorem read_u64_array_refusal (h : Refines m) {input : Slice Std.U8} {off : Std.Usize} {e : m.E}
    (he : m.read_u64_array input off = ok (.Err e)) :
    m.code e = IAD ∧ input.val.length < off.val + 400 := by
  by_cases hfit : off.val + 400 ≤ input.val.length
  · obtain ⟨a, ha, -⟩ := h.read_u64_array input off hfit
    rw [ha, Result.ok.injEq] at he
    cases he
  · obtain ⟨e', he', hc⟩ := h.read_u64_array_out input off (by omega)
    rw [he', Result.ok.injEq, core.result.Result.Err.injEq] at he
    subst he
    exact ⟨hc, by omega⟩

/-- `write_u64_array` returns `Ok` exactly when the 400 bytes of the ring fit inside the slice. -/
theorem write_u64_array_ok_iff (h : Refines m) (out : Slice Std.U8) (off : Std.Usize)
    (vs : Array Std.U64 50#usize) :
    (∃ out', m.write_u64_array out off vs = ok (.Ok (), out')) ↔
      off.val + 400 ≤ out.val.length := by
  constructor
  · rintro ⟨o, ho⟩
    refine Classical.byContradiction fun hn => ?_
    obtain ⟨e, o', he, -, -⟩ := h.write_u64_array_out out off vs (by omega)
    rw [ho, Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨h1, -⟩ := he
    cases h1
  · intro hfit
    obtain ⟨o, ho, -⟩ := h.write_u64_array out off vs hfit
    exact ⟨o, ho⟩

/-- Every refusal of `write_u64_array` is `InvalidAccountData`, on a slice where the 400 bytes do
    not fit; the slice it returns holds the bytes of the `(length - offset) / 8` first cells at the
    offset, every other byte unchanged. -/
theorem write_u64_array_refusal (h : Refines m) {out out' : Slice Std.U8} {off : Std.Usize}
    {vs : Array Std.U64 50#usize} {e : m.E}
    (he : m.write_u64_array out off vs = ok (.Err e, out')) :
    m.code e = IAD ∧ out.val.length < off.val + 400 ∧
      out'.val.map (·.val) = write (out.val.map (·.val)) off.val
        (RealSpec.BucketCodecM.ring
          ((vs.val.map (·.val)).take ((out.val.length - off.val) / 8))) := by
  by_cases hfit : off.val + 400 ≤ out.val.length
  · obtain ⟨o, ho, -⟩ := h.write_u64_array out off vs hfit
    rw [ho, Result.ok.injEq, Prod.mk.injEq] at he
    obtain ⟨h1, -⟩ := he
    cases h1
  · obtain ⟨e', o', he', hc, hw⟩ := h.write_u64_array_out out off vs (by omega)
    rw [he', Result.ok.injEq, Prod.mk.injEq, core.result.Result.Err.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hc, by omega, hw⟩

end Headline.BucketCodec
