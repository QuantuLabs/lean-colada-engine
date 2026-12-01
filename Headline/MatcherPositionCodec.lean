/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.MatcherPositionCodec
public import Props.MatcherPositionCodec

/-!
# Headline theorems on the two position readers of `state/matcher.rs`

Headline theorems on the two position readers of `state/matcher.rs`, from
`Interface.MatcherPositionCodec` and `Props/MatcherPositionCodec.lean`: what each decoder accepts
and returns, each refusal with its condition, and what an accepted locator or position satisfies.

The theorems take the `Refines` statements of `Interface.MatcherPositionCodec` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.MatcherPositionCodec
open Interface Spec.CodecBytes Spec.MatcherPositionCodec

/-! ## The locator decoder -/

/-- The locator decoder accepts exactly the data that has a byte 378 and passes the lifecycle
    checks and the shape checks on the status. -/
theorem locator_accepts {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8)
    (s : Std.U8) :
    (∃ x, m.locatorDecode b s = ok (.Ok x)) ↔
      378 < b.val.length ∧ lifecycleBad (b.val.map (·.val)) s.val = false ∧
        locatorShape (locatorFields (b.val.map (·.val))) s.val = true := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2, h3, -⟩ := (Props.MatcherPositionCodec.locatorDecode_ok_iff _ _ _).1
      ((h.locatorDecode b s).ok_spec hx)
    exact ⟨by simpa using h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x, hx, -⟩ := (h.locatorDecode b s).spec_ok
      ((Props.MatcherPositionCodec.locatorDecode_ok_iff _ _ _).2 ⟨by simpa using h1, h2, h3, rfl⟩)
    exact ⟨x, hx⟩

/-- The locator the decoder returns reads as the fields at their offsets: the trading session at
    304, the authorization lane at 336, the lane sequence at 368, the lane id at 376. -/
theorem locator_fields {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8)
    (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x)) :
    m.viewL x = locatorFields (b.val.map (·.val)) := by
  obtain ⟨-, -, -, hf⟩ := (Props.MatcherPositionCodec.locatorDecode_ok_iff _ _ _).1
    ((h.locatorDecode b s).ok_spec hx)
  exact hf.symm

/-- Data without a byte 378: refused with `VNextAccountLength` (40). -/
theorem locator_refuses_length {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (hl : b.val.length ≤ 378) :
    ∃ e, m.locatorDecode b s = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_LENGTH :=
  (h.locatorDecode b s).spec_err
    (Props.MatcherPositionCodec.locatorDecode_length _ _ (by simpa using hl))

/-- Then data that fails a lifecycle check on the status: refused with `VNextAccountReserved`
    (43). -/
theorem locator_refuses_lifecycle {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (hl : 378 < b.val.length)
    (hb : lifecycleBad (b.val.map (·.val)) s.val = true) :
    ∃ e, m.locatorDecode b s = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.locatorDecode b s).spec_err
    (Props.MatcherPositionCodec.locatorDecode_lifecycle _ _ (by simpa using hl) hb)

/-- Then a locator that fails the shape checks on the status: refused with
    `VNextAccountReserved` (43). -/
theorem locator_refuses_shape {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (hl : 378 < b.val.length)
    (hb : lifecycleBad (b.val.map (·.val)) s.val = false)
    (hs : locatorShape (locatorFields (b.val.map (·.val))) s.val = false) :
    ∃ e, m.locatorDecode b s = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.locatorDecode b s).spec_err
    (Props.MatcherPositionCodec.locatorDecode_shape _ _ (by simpa using hl) hb hs)

/-- With status 2 the locator returned has a nonzero trading session, a nonzero authorization
    lane, and the two differ. -/
theorem locator_open {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8)
    (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x)) (hs : s.val = 2) :
    (m.viewL x).trading_session ≠ zeros 32 ∧ (m.viewL x).authorization_lane ≠ zeros 32 ∧
      (m.viewL x).trading_session ≠ (m.viewL x).authorization_lane := by
  obtain ⟨-, -, hsh⟩ := (locator_accepts h b s).1 ⟨x, hx⟩
  rw [hs, ← locator_fields h b s x hx] at hsh
  exact (Props.MatcherPositionCodec.locatorShape_open _).1 hsh

/-- With another status the locator returned is zero: both keys zero, lane sequence and lane id
    0. -/
theorem locator_closed {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8)
    (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x)) (hs : s.val ≠ 2) :
    (m.viewL x).trading_session = zeros 32 ∧ (m.viewL x).authorization_lane = zeros 32 ∧
      (m.viewL x).authorization_lane_sequence = 0 ∧ (m.viewL x).authorization_lane_id = 0 := by
  obtain ⟨-, -, hsh⟩ := (locator_accepts h b s).1 ⟨x, hx⟩
  rw [← locator_fields h b s x hx] at hsh
  exact (Props.MatcherPositionCodec.locatorShape_closed _ _ hs).1 hsh

/-- Data the locator decoder accepts: the pending byte 378 is 0 or 1, there are at least 416
    bytes, bytes 414..416 are zero, and byte 413 holds the flags (bit 0 for a nonzero pending byte,
    bit 1 for a nonzero forced-close kind byte 379). -/
theorem locator_basic {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8)
    (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x)) :
    byte (b.val.map (·.val)) 378 ≤ 1 ∧ 416 ≤ b.val.length ∧
      seg (b.val.map (·.val)) 414 2 = zeros 2 ∧
      (b.val.map (·.val))[413]? = some (flags (b.val.map (·.val))) := by
  obtain ⟨-, hb, -⟩ := (locator_accepts h b s).1 ⟨x, hx⟩
  obtain ⟨h1, h2, h3, h4⟩ := Props.MatcherPositionCodec.lifecycle_basic _ _ hb
  exact ⟨h1, by simpa using h2, h3, h4⟩

/-- Accepted and not pending (byte 378 zero): the closed slot (`u64` at 184) and the closed
    timestamp (at 192) are zero. -/
theorem locator_not_pending {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x))
    (hp : byte (b.val.map (·.val)) 378 = 0) :
    u64 (b.val.map (·.val)) 184 = 0 ∧ u64 (b.val.map (·.val)) 192 = 0 :=
  Props.MatcherPositionCodec.lifecycle_not_pending _ _ ((locator_accepts h b s).1 ⟨x, hx⟩).2.1 hp

/-- Accepted and pending (byte 378 nonzero): a status 2, 3, 4 or 5, a nonzero open nonce (at
    272), a zero closed timestamp when the closed slot is zero, a zero closed slot when the
    terminal nonce (at 288) is zero. -/
theorem locator_pending {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x))
    (hp : byte (b.val.map (·.val)) 378 ≠ 0) :
    (s.val = 2 ∨ s.val = 3 ∨ s.val = 4 ∨ s.val = 5) ∧ u64 (b.val.map (·.val)) 272 ≠ 0 ∧
      (u64 (b.val.map (·.val)) 184 = 0 → u64 (b.val.map (·.val)) 192 = 0) ∧
      (u64 (b.val.map (·.val)) 288 = 0 → u64 (b.val.map (·.val)) 184 = 0) :=
  Props.MatcherPositionCodec.lifecycle_pending _ _ ((locator_accepts h b s).1 ⟨x, hx⟩).2.1 hp

/-- Accepted, pending, status 2: the final nonce (at 280), the terminal nonce, the closed slot and
    the closed timestamp are zero. -/
theorem locator_pending_open {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x))
    (hs : s.val = 2) (hp : byte (b.val.map (·.val)) 378 ≠ 0) :
    u64 (b.val.map (·.val)) 280 = 0 ∧ u64 (b.val.map (·.val)) 288 = 0 ∧
      u64 (b.val.map (·.val)) 184 = 0 ∧ u64 (b.val.map (·.val)) 192 = 0 := by
  have hb := ((locator_accepts h b s).1 ⟨x, hx⟩).2.1
  rw [hs] at hb
  exact Props.MatcherPositionCodec.lifecycle_open _ hb hp

/-- Accepted, pending, status 3: a nonzero terminal nonce, a zero final nonce, a nonzero closed
    slot. -/
theorem locator_pending_closing {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x))
    (hs : s.val = 3) (hp : byte (b.val.map (·.val)) 378 ≠ 0) :
    u64 (b.val.map (·.val)) 288 ≠ 0 ∧ u64 (b.val.map (·.val)) 280 = 0 ∧
      u64 (b.val.map (·.val)) 184 ≠ 0 := by
  have hb := ((locator_accepts h b s).1 ⟨x, hx⟩).2.1
  rw [hs] at hb
  exact Props.MatcherPositionCodec.lifecycle_closing _ hb hp

/-- Accepted, pending, status 4 or 5: a nonzero final nonce, and a nonzero closed slot when the
    terminal nonce is nonzero. -/
theorem locator_pending_final {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (s : Std.U8) (x : m.L) (hx : m.locatorDecode b s = ok (.Ok x))
    (hs : s.val = 4 ∨ s.val = 5) (hp : byte (b.val.map (·.val)) 378 ≠ 0) :
    u64 (b.val.map (·.val)) 280 ≠ 0 ∧
      (u64 (b.val.map (·.val)) 288 ≠ 0 → u64 (b.val.map (·.val)) 184 ≠ 0) :=
  Props.MatcherPositionCodec.lifecycle_final _ _ ((locator_accepts h b s).1 ⟨x, hx⟩).2.1 hp hs

/-! ## The position decoder -/

/-- `decode` accepts exactly the bytes that pass the checks of `header` (416 bytes, the
    discriminator `posclv16`, the version 1, bytes 11..16 zero), with bytes 244..248 zero, an
    accrued byte 412 of at most 1, a status byte 9 of at most 5, that the locator decoder accepts
    on that status, and whose fields pass the forced-close checks. -/
theorem decode_accepts {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8) :
    (∃ x, m.decode b = ok (.Ok x)) ↔
      header (b.val.map (·.val)) = true ∧ seg (b.val.map (·.val)) 244 4 = zeros 4 ∧
        byte (b.val.map (·.val)) 412 ≤ 1 ∧ byte (b.val.map (·.val)) 9 ≤ 5 ∧
        (∃ l, locatorDecode (b.val.map (·.val)) (byte (b.val.map (·.val)) 9) = .ok l) ∧
        forcedOk (fields (b.val.map (·.val))) (byte (b.val.map (·.val)) 378) = true := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ :=
      (Props.MatcherPositionCodec.decode_ok_iff _ _).1 ((h.decode b).ok_spec hx)
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    obtain ⟨x, hx, -⟩ := (h.decode b).spec_ok
      ((Props.MatcherPositionCodec.decode_ok_iff _ _).2 ⟨h1, h2, h3, h4, h5, h6, rfl⟩)
    exact ⟨x, hx⟩

/-- The position `decode` returns reads as the fields at their offsets
    (`Spec.MatcherPositionCodec.fields`). -/
theorem decode_fields {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8)
    (x : m.P) (hx : m.decode b = ok (.Ok x)) : m.view x = fields (b.val.map (·.val)) := by
  obtain ⟨-, -, -, -, -, -, hf⟩ :=
    (Props.MatcherPositionCodec.decode_ok_iff _ _).1 ((h.decode b).ok_spec hx)
  exact hf.symm

/-- A position `decode` returns has a status of at most 5; the data passes the lifecycle checks
    and the locator-shape checks on that status, and the position passes the forced-close
    checks. -/
theorem decode_checks {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m) (b : Slice Std.U8)
    (x : m.P) (hx : m.decode b = ok (.Ok x)) :
    (m.view x).status ≤ 5 ∧ lifecycleBad (b.val.map (·.val)) (m.view x).status = false ∧
      locatorShape (locatorFields (b.val.map (·.val))) (m.view x).status = true ∧
      forcedOk (m.view x) (byte (b.val.map (·.val)) 378) = true :=
  Props.MatcherPositionCodec.decode_checks _ _ ((h.decode b).ok_spec hx)

/-- When `decode` accepts, the locator decoder accepts the same data on the status returned. -/
theorem decode_locator_accepts {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (x : m.P) (hx : m.decode b = ok (.Ok x)) (s : Std.U8)
    (hs : s.val = (m.view x).status) : ∃ l, m.locatorDecode b s = ok (.Ok l) := by
  obtain ⟨-, -, -, -, ⟨l, hl⟩, -, hf⟩ :=
    (Props.MatcherPositionCodec.decode_ok_iff _ _).1 ((h.decode b).ok_spec hx)
  have e : (m.view x).status = byte (b.val.map (·.val)) 9 := by
    rw [← hf]
    try rfl
  rw [e] at hs
  obtain ⟨y, hy, -⟩ := (h.locatorDecode b s).spec_ok (w := l) (by rw [hs]; exact hl)
  exact ⟨y, hy⟩

/-- The forced-close kind of a position `decode` returns is 0, 1 or 2. -/
theorem decode_forced_kind {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (x : m.P) (hx : m.decode b = ok (.Ok x)) :
    (m.view x).forced_close_kind ≤ 2 := by
  have hf := (decode_checks h b x hx).2.2.2
  by_cases hk : (m.view x).forced_close_kind ≤ 2
  · exact hk
  · exfalso
    have k0 : (m.view x).forced_close_kind ≠ 0 := by omega
    have k1 : (m.view x).forced_close_kind ≠ 1 := by omega
    have k2 : (m.view x).forced_close_kind ≠ 2 := by omega
    simp [forcedOk, k0, k1, k2] at hf

/-- Input of a length other than 416: refused with `VNextAccountLength` (40). -/
theorem decode_refuses_length {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length ≠ 416) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_LENGTH :=
  (h.decode b).spec_err (Props.MatcherPositionCodec.decode_length _ (by simpa using hl))

/-- 416 bytes not starting with `posclv16`: refused with `VNextAccountDiscriminator` (41). -/
theorem decode_refuses_discriminator {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 416) (hd : seg (b.val.map (·.val)) 0 8 ≠ DISC) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_DISCRIMINATOR :=
  (h.decode b).spec_err (Props.MatcherPositionCodec.decode_discriminator _ (by simpa using hl) hd)

/-- Then a byte 8 other than 1: refused with `VNextAccountVersion` (42). -/
theorem decode_refuses_version {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 416) (hd : seg (b.val.map (·.val)) 0 8 = DISC)
    (h8 : seg (b.val.map (·.val)) 8 1 ≠ [1]) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_VERSION :=
  (h.decode b).spec_err (Props.MatcherPositionCodec.decode_version _ (by simpa using hl) hd h8)

/-- Then a nonzero byte in 11..16: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_reserved {m : MatcherPositionCodec.Model}
    (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 416) (hd : seg (b.val.map (·.val)) 0 8 = DISC)
    (h8 : seg (b.val.map (·.val)) 8 1 = [1]) (hz : seg (b.val.map (·.val)) 11 5 ≠ zeros 5) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.MatcherPositionCodec.decode_reserved _ (by simpa using hl) hd h8 hz)

/-- Then a nonzero byte in 244..248: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_gap {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 244 4 ≠ zeros 4) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.MatcherPositionCodec.decode_gap _ hh hg)

/-- Then an accrued byte 412 above 1: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_accrued {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 244 4 = zeros 4) (ha : 1 < byte (b.val.map (·.val)) 412) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.MatcherPositionCodec.decode_accrued _ hh hg ha)

/-- Then a status byte 9 above 5: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_status {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 244 4 = zeros 4) (ha : byte (b.val.map (·.val)) 412 ≤ 1)
    (hs : 5 < byte (b.val.map (·.val)) 9) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.MatcherPositionCodec.decode_status _ hh hg ha hs)

/-- Then, when the locator decoder refuses the data on the status, `decode` refuses with the same
    code. -/
theorem decode_refuses_locator {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 244 4 = zeros 4) (ha : byte (b.val.map (·.val)) 412 ≤ 1)
    (hs : byte (b.val.map (·.val)) 9 ≤ 5) (s : Std.U8) (hsv : s.val = byte (b.val.map (·.val)) 9)
    (e : m.E) (he : m.locatorDecode b s = ok (.Err e)) :
    ∃ e', m.decode b = ok (.Err e') ∧ m.code e' = m.code e := by
  have hl := (h.locatorDecode b s).err_spec he
  rw [hsv] at hl
  exact (h.decode b).spec_err (Props.MatcherPositionCodec.decode_locator _ hh hg ha hs _ hl)

/-- Then, the locator decoder accepting, fields that fail the forced-close checks: refused with
    `VNextAccountReserved` (43). -/
theorem decode_refuses_forced {m : MatcherPositionCodec.Model} (h : MatcherPositionCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 244 4 = zeros 4) (ha : byte (b.val.map (·.val)) 412 ≤ 1)
    (hs : byte (b.val.map (·.val)) 9 ≤ 5) (s : Std.U8) (hsv : s.val = byte (b.val.map (·.val)) 9)
    (l : m.L) (hl : m.locatorDecode b s = ok (.Ok l))
    (hf : forcedOk (fields (b.val.map (·.val))) (byte (b.val.map (·.val)) 378) = false) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED := by
  have hl' := (h.locatorDecode b s).ok_spec hl
  rw [hsv] at hl'
  exact (h.decode b).spec_err (Props.MatcherPositionCodec.decode_forced _ hh hg ha hs _ hl' hf)

end Headline.MatcherPositionCodec
