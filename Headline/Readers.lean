/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.AccountsRead
public import Interface.EpisodeRead
public import Interface.OracleAdmit
public import Interface.Liveness
public import Props.ExitTimeout

/-!
# Headline theorems on the extracted byte readers

Headline theorems on the extracted byte readers, from `Interface.AccountsRead`,
`Interface.EpisodeRead`, `Interface.OracleAdmit`, `Interface.Liveness` and the exit timeout of
`Props/ExitTimeout.lean`.

Rust source: `state/accounts.rs`, `state/episode.rs` and `oracle/caps.rs` under
`programs/engine/src` at commit 8f7606dd, as `Interface.AccountsRead` gives it.

The theorems take the `Refines` statements of `Interface.AccountsRead`, `Interface.EpisodeRead`,
`Interface.OracleAdmit` and `Interface.Liveness` as hypotheses; the extracted code and the proofs
that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Readers
open Interface

/-- `read_u64` returns the little-endian value of the 8 bytes at the offset when they are inside
    the input, and `InvalidAccountData` when they are not; it never panics. -/
theorem account_read_u64 {m : AccountsRead.Model} (h : AccountsRead.Refines m)
    (input : Slice Std.U8) (off : Std.Usize) :
    (off.val + 8 ≤ input.val.length →
      ∃ v, m.read_u64 input off = ok (.Ok v) ∧
        v.val = leNum (input.val.slice off.val (off.val + 8))) ∧
    (input.val.length < off.val + 8 →
      ∃ e, m.read_u64 input off = ok (.Err e) ∧ m.code e = AccountsRead.INVALID_ACCOUNT_DATA) :=
  ⟨(h.read_u64 input off).fits, (h.read_u64 input off).short⟩

/-- At the program candidate 006d4f53, the episode `read_u64`, with `offset + 8` at most
    `usize::MAX`, returns the little-endian value of the 8 bytes at the offset when they are inside
    the input, and `InvalidAccountData` when they are not; it never panics. -/
theorem episode_read_u64 {m : EpisodeRead.Model} (h : EpisodeRead.Refines m)
    (input : Slice Std.U8) (off : Std.Usize) (ho : off.val + 8 ≤ Usize.max) :
    (off.val + 8 ≤ input.val.length →
      ∃ v, m.read_u64 input off = ok (.Ok v) ∧
        v.val = leNum (input.val.slice off.val (off.val + 8))) ∧
    (input.val.length < off.val + 8 →
      ∃ e, m.read_u64 input off = ok (.Err e) ∧ m.code e = EpisodeRead.INVALID_ACCOUNT_DATA) :=
  ⟨(h.read_u64 input off ho).fits, (h.read_u64 input off ho).short⟩

/-- At the program candidate 006d4f53, the episode `read_i64`, with `offset + 8` at most
    `usize::MAX`, returns the `i64` whose 64 bits are the little-endian value of the 8 bytes at the
    offset when they are inside the input, and `InvalidAccountData` when they are not; it never
    panics. -/
theorem episode_read_i64 {m : EpisodeRead.Model} (h : EpisodeRead.Refines m)
    (input : Slice Std.U8) (off : Std.Usize) (ho : off.val + 8 ≤ Usize.max) :
    (off.val + 8 ≤ input.val.length →
      ∃ v, m.read_i64 input off = ok (.Ok v) ∧
        v.bv.toNat = leNum (input.val.slice off.val (off.val + 8))) ∧
    (input.val.length < off.val + 8 →
      ∃ e, m.read_i64 input off = ok (.Err e) ∧ m.code e = EpisodeRead.INVALID_ACCOUNT_DATA) :=
  ⟨(h.read_i64 input off ho).fits, (h.read_i64 input off ho).short⟩

/-- On an account of at least 325 bytes of kind 0 (u32 at 12..16), `canonical_ticker` accepts
    exactly when the 12 bytes at 313..325 are zero. -/
theorem ticker_kind_zero {m : OracleAdmit.Model} (h : OracleAdmit.Refines m) {data : Slice Std.U8}
    (hl : 325 ≤ data.val.length) (hk : leNum (data.val.slice 12 16) = 0) :
    m.canonical_ticker data = ok ((data.val.slice 313 325).all (fun x => decide (x = 0#u8))) := by
  rw [h.canonical_ticker data hl]
  unfold OracleAdmit.tickerOk
  rw [ite_eq_left hk]

/-- On an account of at least 325 bytes of a kind other than 0 and 1, `canonical_ticker`
    refuses. -/
theorem ticker_other_kind {m : OracleAdmit.Model} (h : OracleAdmit.Refines m) {data : Slice Std.U8}
    (hl : 325 ≤ data.val.length) (h0 : leNum (data.val.slice 12 16) ≠ 0)
    (h1 : leNum (data.val.slice 12 16) ≠ 1) : m.canonical_ticker data = ok false := by
  rw [h.canonical_ticker data hl]
  unfold OracleAdmit.tickerOk
  rw [ite_eq_right h0, ite_eq_right h1]

/-- When `t1` returns true, the data is a 512-byte snapshot starting with `MIMIRSNP`, its slot
    (u64 at 116) is more than 3,600 slots and its publish time (i64 at 132) more than 1,800 seconds
    before now, and its valid-until slot (u64 at 124) is before now. -/
theorem t1_true_stale_snapshot {m : Liveness.Model} (h : Liveness.Refines m) {s : Slice Std.U8}
    {now_slot : Std.U64} {now_unix : Std.I64} (ht : m.t1 s now_slot now_unix = ok true) :
    s.val.length = 512 ∧ s.val.slice 0 8 = Liveness.magic ∧
      ∃ slot valid_until : Std.U64, ∃ publish_time : Std.I64,
        slot.val = leNum (s.val.slice 116 124) ∧ valid_until.val = leNum (s.val.slice 124 132) ∧
        publish_time.bv.toNat = leNum (s.val.slice 132 140) ∧
        slot.val + 3600 < now_slot.val ∧ publish_time.val + 1800 < now_unix.val ∧
        valid_until.val < now_slot.val := by
  have hl : 140 ≤ s.val.length := by
    by_cases hc : 140 ≤ s.val.length
    · exact hc
    · rw [h.t1_short s now_slot now_unix (by omega)] at ht
      exact absurd ht fail_not_ok
  obtain ⟨slot, vu, pt, h1, h2, h3, h4⟩ := h.t1 s now_slot now_unix hl
  rw [h4] at ht
  have hr := Result.ok_injective ht
  unfold Liveness.t1Rule at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨a, b, c⟩ := RealSpec.ExitTimeout.timeout_needs_both hr.2
  have hH := hr.1.1.1.1.1.1
  unfold Liveness.headerOk at hH
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hH
  exact ⟨hH.1.1.1, hH.1.1.2, slot, vu, pt, h1, h2, h3, a, b, c⟩

/-- On data shorter than 140 bytes, `t1` panics instead of returning: it reads bytes 116..140
    before it checks the header. -/
theorem t1_short_panics {m : Liveness.Model} (h : Liveness.Refines m) {s : Slice Std.U8}
    (now_slot : Std.U64) (now_unix : Std.I64) (hs : s.val.length < 140) :
    m.t1 s now_slot now_unix = fail .panic :=
  h.t1_short s now_slot now_unix hs

end Headline.Readers
