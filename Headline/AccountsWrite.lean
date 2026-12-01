/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.AccountsWrite
public import Interface.AccountsRead

/-!
# Headline theorems on the extracted byte writers

Headline theorems on the extracted byte writers, readers and checks of `state/accounts.rs`
(`Interface/AccountsWrite.lean`), programs/engine at the program candidate d8a4d29f. Each
writer returns `Ok` exactly when its bytes fit inside the output: it then puts them at its
offset and keeps every other byte; otherwise it returns `InvalidAccountData` and leaves the
bytes of the output as they were. A number written by `write_u16`, `write_u32`, `write_u64` or
`write_u128` is the little-endian value of the bytes written; `read_i16`, `read_i64`,
`read_i128` and `read_u192` read back what `write_i16`, `write_i64`, `write_i128` and
`write_u192` wrote; `decode_header` accepts the output of `encode_header`; `encode_prefix` puts
the market, the incarnation, the descriptor and its hash at 16, 48, 56 and 88; `decode_header`,
`require_zero` and `U192VNext::is_zero` answer exactly their plain condition. The readers of
`Interface/AccountsRead.lean` read back what `write_u16`, `write_u32`, `write_u64`,
`write_u128`, `write_array32` and `write_bytes` wrote.

The theorems take the `Refines` statements of `Interface.AccountsWrite` and `Interface.AccountsRead`
as hypotheses; the extracted code and the proofs that it satisfies them are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.AccountsWrite
open Interface (readR leNum)
open Interface.AccountsWrite
open RealSpec.AccountsWrite (INVALID_DATA leBytes twos signed put putAll limbPieces headerPieces
  prefixPieces requireZero decodeHeader leBytes_length leValue_leBytes_of_lt put_length put_take
  put_read put_drop putAll_one putAll_ok_iff putAll_header putAll_prefix putAll_limbs put_slice
  signed_twos16 signed_twos64 signed_twos128)

/-! ## Bytes as values -/

/-- Two lists of bytes with the same values are equal. -/
theorem vals_inj {l l' : List Std.U8} (h : vals l = vals l') : l = l' := by
  have hinj : Function.Injective (List.map (fun x : Std.U8 => x.val)) :=
    List.map_injective_iff.mpr (fun _ _ hab => UScalar.eq_of_val_eq hab)
  exact hinj h

theorem vals_length (l : List Std.U8) : (vals l).length = l.length := by simp [vals]

theorem vals_take (l : List Std.U8) (n : Nat) : vals (l.take n) = (vals l).take n := by
  simp [vals]

theorem vals_drop (l : List Std.U8) (n : Nat) : vals (l.drop n) = (vals l).drop n := by
  simp [vals]

theorem vals_slice (l : List Std.U8) (a b : Nat) :
    vals (l.slice a b) = ((vals l).drop a).take (b - a) := by
  unfold List.slice
  rw [vals_take, vals_drop]

/-- A Rust `Result<(), E>` read as `Ok` is `Ok(())`. -/
theorem readR_ok {E : Type} {code : E → Nat} {f : Unit → Unit} {r : core.result.Result Unit E}
    (h : readR code f r = .ok ()) : r = .Ok () := by
  cases r with
  | Ok u => rfl
  | Err e => simp [readR] at h

/-- A Rust `Result<(), E>` read as the error code `c` is an `Err e` whose code is `c`. -/
theorem readR_err {E : Type} {code : E → Nat} {f : Unit → Unit} {r : core.result.Result Unit E}
    {c : Nat} (h : readR code f r = .error c) : ∃ e, r = .Err e ∧ code e = c := by
  cases r with
  | Ok u => simp [readR] at h
  | Err e => exact ⟨e, rfl, by simpa [readR] using h⟩

/-- `out'` has the length of `out`, the bytes of `out` before `o` and the bytes of `out` from
    `o + n` on. -/
def Keeps (out out' : Slice Std.U8) (o n : Nat) : Prop :=
  out'.val.length = out.val.length ∧ out'.val.take o = out.val.take o ∧
    out'.val.drop (o + n) = out.val.drop (o + n)

theorem keeps_of_put {out out' : Slice Std.U8} {o : Nat} {w : List Nat}
    (hv : vals out'.val = put (vals out.val) o w) (hf : o + w.length ≤ out.val.length) :
    Keeps out out' o w.length := by
  have hf' : o + w.length ≤ (vals out.val).length := by rw [vals_length]; exact hf
  refine ⟨?_, ?_, ?_⟩
  · rw [← vals_length out'.val, hv, put_length hf', vals_length]
  · exact vals_inj (by rw [vals_take, vals_take, hv, put_take hf'])
  · exact vals_inj (by rw [vals_drop, vals_drop, hv, put_drop hf'])

/-! ## Writers -/

/-- A writer of the bytes `w` at `o`: when `w` fits inside `out` it returns `Ok`, the bytes at
    `o` of the output are `w` and the other bytes are those of `out`; otherwise it returns
    `InvalidAccountData` and the bytes of `out`. -/
theorem writes_one {E : Type} {code : E → Nat} {out : Slice Std.U8} {o : Nat} {w : List Nat}
    {x : Result (core.result.Result Unit E × Slice Std.U8)} (hx : Writes code out [(o, w)] x) :
    ∃ r out', x = ok (r, out') ∧
      (o + w.length ≤ out.val.length →
        r = .Ok () ∧ vals (out'.val.slice o (o + w.length)) = w ∧ Keeps out out' o w.length) ∧
      (out.val.length < o + w.length →
        (∃ e, r = .Err e ∧ code e = INVALID_DATA) ∧ out'.val = out.val) := by
  obtain ⟨r, out', hx, hv, hr⟩ := hx
  refine ⟨r, out', hx, fun hf => ?_, fun hs => ?_⟩
  · have hf' : o + w.length ≤ (vals out.val).length := by rw [vals_length]; exact hf
    rw [putAll_one, ite_eq_left hf'] at hv hr
    have hv' : vals out'.val = put (vals out.val) o w := hv
    refine ⟨readR_ok (hr.trans rfl), ?_, keeps_of_put hv' hf⟩
    rw [vals_slice, hv', Nat.add_sub_cancel_left, put_read hf']
  · have hs' : ¬ o + w.length ≤ (vals out.val).length := by rw [vals_length]; omega
    rw [putAll_one, ite_eq_right hs'] at hv hr
    exact ⟨readR_err (hr.trans rfl), vals_inj hv⟩

/-- A writer of the `n` little-endian bytes of a number `t < 256 ^ n` at `o`: when they fit
    inside `out` it returns `Ok`, the little-endian value of the `n` bytes at `o` of the output is
    `t` and the other bytes are those of `out`; otherwise it returns `InvalidAccountData` and the
    bytes of `out`. -/
theorem writes_num {E : Type} {code : E → Nat} {out : Slice Std.U8} {o n t : Nat}
    {x : Result (core.result.Result Unit E × Slice Std.U8)}
    (hx : Writes code out [(o, leBytes n t)] x) (ht : t < 256 ^ n) :
    ∃ r out', x = ok (r, out') ∧
      (o + n ≤ out.val.length →
        r = .Ok () ∧ leNum (out'.val.slice o (o + n)) = t ∧ Keeps out out' o n) ∧
      (out.val.length < o + n →
        (∃ e, r = .Err e ∧ code e = INVALID_DATA) ∧ out'.val = out.val) := by
  obtain ⟨r, out', hx, hf, hs⟩ := writes_one hx
  rw [leBytes_length] at hf hs
  refine ⟨r, out', hx, fun h1 => ?_, hs⟩
  obtain ⟨hr, hsl, hk⟩ := hf h1
  exact ⟨hr, by rw [leNum_eq, hsl, leValue_leBytes_of_lt ht], hk⟩

/-- A writer of the pieces `ps` returns `Ok` exactly when every piece fits inside `out`, and
    `InvalidAccountData` otherwise. -/
theorem writes_ok_iff {E : Type} {code : E → Nat} {out : Slice Std.U8}
    {ps : List (Nat × List Nat)} {x : Result (core.result.Result Unit E × Slice Std.U8)}
    (hx : Writes code out ps x) :
    ∃ r out', x = ok (r, out') ∧
      (r = .Ok () ↔ ∀ p ∈ ps, p.1 + p.2.length ≤ out.val.length) ∧
      ∀ e, r = .Err e → code e = INVALID_DATA := by
  obtain ⟨r, out', hx, -, hr⟩ := hx
  have key := putAll_ok_iff ps (vals out.val)
  rw [vals_length] at key
  refine ⟨r, out', hx, ?_⟩
  by_cases hc : (putAll ps (vals out.val)).1 = true
  · rw [ite_eq_left hc] at hr
    have hr' := readR_ok hr
    subst hr'
    exact ⟨⟨fun _ => key.mp hc, fun _ => rfl⟩, fun e he => nomatch he⟩
  · rw [ite_eq_right hc] at hr
    obtain ⟨e, he, hce⟩ := readR_err hr
    subst he
    refine ⟨⟨fun h' => (nomatch h'), fun h' => absurd (key.mpr h') hc⟩, fun e' he' => ?_⟩
    cases he'
    exact hce

variable {m : Model}

/-- `write_bytes out off v` returns `Ok` when the bytes of `v` fit inside `out` at `off`: the bytes
    at `off` of the output are then those of `v` and the other bytes are those of `out`;
    otherwise it returns `InvalidAccountData` and the bytes of `out`. -/
theorem write_bytes_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize)
    (v : Slice Std.U8) :
    ∃ r out', m.write_bytes out off v = ok (r, out') ∧
      (off.val + v.val.length ≤ out.val.length → r = .Ok () ∧
        out'.val.slice off.val (off.val + v.val.length) = v.val ∧
        Keeps out out' off.val v.val.length) ∧
      (out.val.length < off.val + v.val.length →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) := by
  obtain ⟨r, out', hx, hf, hs⟩ := writes_one (h.write_bytes out off v)
  rw [vals_length] at hf hs
  refine ⟨r, out', hx, fun h1 => ?_, hs⟩
  obtain ⟨hr, hsl, hk⟩ := hf h1
  exact ⟨hr, vals_inj hsl, hk⟩

/-- `write_array32 out off v` returns `Ok` when `off + 32 ≤ out.len()`: the 32 bytes at `off` of
    the output are then those of `v` and the other bytes are those of `out`; otherwise it returns
    `InvalidAccountData` and the bytes of `out`. -/
theorem write_array32_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize)
    (v : Array Std.U8 32#usize) :
    ∃ r out', m.write_array32 out off v = ok (r, out') ∧
      (off.val + 32 ≤ out.val.length → r = .Ok () ∧
        out'.val.slice off.val (off.val + 32) = v.val ∧ Keeps out out' off.val 32) ∧
      (out.val.length < off.val + 32 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) := by
  have h32 : (vals v.val).length = 32 := by rw [vals_length]; exact v.property
  obtain ⟨r, out', hx, hf, hs⟩ := writes_one (h.write_array32 out off v)
  rw [h32] at hf hs
  refine ⟨r, out', hx, fun h1 => ?_, hs⟩
  obtain ⟨hr, hsl, hk⟩ := hf h1
  exact ⟨hr, vals_inj hsl, hk⟩

/-- `write_u8 out off v` returns `Ok` when `off < out.len()`: byte `off` of the output is then `v`
    and the other bytes are those of `out`; otherwise it returns `InvalidAccountData` and the
    bytes of `out`. -/
theorem write_u8_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U8) :
    ∃ r out', m.write_u8 out off v = ok (r, out') ∧
      (off.val + 1 ≤ out.val.length → r = .Ok () ∧
        out'.val.slice off.val (off.val + 1) = [v] ∧ Keeps out out' off.val 1) ∧
      (out.val.length < off.val + 1 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) := by
  obtain ⟨r, out', hx, hf, hs⟩ := writes_one (h.write_u8 out off v)
  rw [List.length_singleton] at hf hs
  refine ⟨r, out', hx, fun h1 => ?_, hs⟩
  obtain ⟨hr, hsl, hk⟩ := hf h1
  exact ⟨hr, vals_inj hsl, hk⟩

/-- `write_u16 out off v` returns `Ok` when `off + 2 ≤ out.len()`: the little-endian value of the 2
    bytes at `off` of the output is then `v` and the other bytes are those of `out`; otherwise it
    returns `InvalidAccountData` and the bytes of `out`. -/
theorem write_u16_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U16) :
    ∃ r out', m.write_u16 out off v = ok (r, out') ∧
      (off.val + 2 ≤ out.val.length → r = .Ok () ∧
        leNum (out'.val.slice off.val (off.val + 2)) = v.val ∧ Keeps out out' off.val 2) ∧
      (out.val.length < off.val + 2 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) :=
  writes_num (h.write_u16 out off v) (Nat.lt_of_lt_of_eq v.hBounds (by decide))

/-- `write_u32 out off v`: as `write_u16`, with the 4 bytes at `off`. -/
theorem write_u32_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U32) :
    ∃ r out', m.write_u32 out off v = ok (r, out') ∧
      (off.val + 4 ≤ out.val.length → r = .Ok () ∧
        leNum (out'.val.slice off.val (off.val + 4)) = v.val ∧ Keeps out out' off.val 4) ∧
      (out.val.length < off.val + 4 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) :=
  writes_num (h.write_u32 out off v) (Nat.lt_of_lt_of_eq v.hBounds (by decide))

/-- `write_u64 out off v`: as `write_u16`, with the 8 bytes at `off`. -/
theorem write_u64_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U64) :
    ∃ r out', m.write_u64 out off v = ok (r, out') ∧
      (off.val + 8 ≤ out.val.length → r = .Ok () ∧
        leNum (out'.val.slice off.val (off.val + 8)) = v.val ∧ Keeps out out' off.val 8) ∧
      (out.val.length < off.val + 8 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) :=
  writes_num (h.write_u64 out off v) (Nat.lt_of_lt_of_eq v.hBounds (by decide))

/-- `write_u128 out off v`: as `write_u16`, with the 16 bytes at `off`. -/
theorem write_u128_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U128) :
    ∃ r out', m.write_u128 out off v = ok (r, out') ∧
      (off.val + 16 ≤ out.val.length → r = .Ok () ∧
        leNum (out'.val.slice off.val (off.val + 16)) = v.val ∧ Keeps out out' off.val 16) ∧
      (out.val.length < off.val + 16 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) :=
  writes_num (h.write_u128 out off v) (Nat.lt_of_lt_of_eq v.hBounds (by decide))

/-- `write_i16 out off v` returns `Ok` when `off + 2 ≤ out.len()`: the 2 bytes at `off` of the
    output, read as a two's complement number, are then `v` and the other bytes are those of
    `out`; otherwise it returns `InvalidAccountData` and the bytes of `out`. -/
theorem write_i16_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.I16) :
    ∃ r out', m.write_i16 out off v = ok (r, out') ∧
      (off.val + 2 ≤ out.val.length → r = .Ok () ∧
        signed 16 (leNum (out'.val.slice off.val (off.val + 2))) = v.val ∧
        Keeps out out' off.val 2) ∧
      (out.val.length < off.val + 2 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) := by
  have hv := signed_twos16 v.val v.hmin v.hmax
  obtain ⟨r, out', hx, hf, hs⟩ :=
    writes_num (h.write_i16 out off v) (Nat.lt_of_lt_of_eq hv.2 (by decide))
  refine ⟨r, out', hx, fun h1 => ?_, hs⟩
  obtain ⟨hr, hn, hk⟩ := hf h1
  exact ⟨hr, by rw [hn, hv.1], hk⟩

/-- `write_i64 out off v`: as `write_i16`, with the 8 bytes at `off`. -/
theorem write_i64_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.I64) :
    ∃ r out', m.write_i64 out off v = ok (r, out') ∧
      (off.val + 8 ≤ out.val.length → r = .Ok () ∧
        signed 64 (leNum (out'.val.slice off.val (off.val + 8))) = v.val ∧
        Keeps out out' off.val 8) ∧
      (out.val.length < off.val + 8 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) := by
  have hv := signed_twos64 v.val v.hmin v.hmax
  obtain ⟨r, out', hx, hf, hs⟩ :=
    writes_num (h.write_i64 out off v) (Nat.lt_of_lt_of_eq hv.2 (by decide))
  refine ⟨r, out', hx, fun h1 => ?_, hs⟩
  obtain ⟨hr, hn, hk⟩ := hf h1
  exact ⟨hr, by rw [hn, hv.1], hk⟩

/-- `write_i128 out off v`: as `write_i16`, with the 16 bytes at `off`. -/
theorem write_i128_puts (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.I128) :
    ∃ r out', m.write_i128 out off v = ok (r, out') ∧
      (off.val + 16 ≤ out.val.length → r = .Ok () ∧
        signed 128 (leNum (out'.val.slice off.val (off.val + 16))) = v.val ∧
        Keeps out out' off.val 16) ∧
      (out.val.length < off.val + 16 →
        (∃ e, r = .Err e ∧ m.code e = INVALID_DATA) ∧ out'.val = out.val) := by
  have hv := signed_twos128 v.val v.hmin v.hmax
  obtain ⟨r, out', hx, hf, hs⟩ :=
    writes_num (h.write_i128 out off v) (Nat.lt_of_lt_of_eq hv.2 (by decide))
  refine ⟨r, out', hx, fun h1 => ?_, hs⟩
  obtain ⟨hr, hn, hk⟩ := hf h1
  exact ⟨hr, by rw [hn, hv.1], hk⟩

/-! ## Readers -/

/-- `read_i16 input off` returns the number whose two's complement is the little-endian value of
    the 2 bytes at `off` when they are inside the input, and `InvalidAccountData` otherwise. -/
theorem read_i16_checked (h : Refines m) (input : Slice Std.U8) (off : Std.Usize) :
    (off.val + 2 ≤ input.val.length → ∃ x, m.read_i16 input off = ok (.Ok x) ∧
      x.val = signed 16 (leNum (input.val.slice off.val (off.val + 2)))) ∧
    (input.val.length < off.val + 2 →
      ∃ e, m.read_i16 input off = ok (.Err e) ∧ m.code e = INVALID_DATA) :=
  ⟨(h.read_i16 input off).fits, (h.read_i16 input off).short⟩

/-- `read_i64 input off`: as `read_i16`, with the 8 bytes at `off`. -/
theorem read_i64_checked (h : Refines m) (input : Slice Std.U8) (off : Std.Usize) :
    (off.val + 8 ≤ input.val.length → ∃ x, m.read_i64 input off = ok (.Ok x) ∧
      x.val = signed 64 (leNum (input.val.slice off.val (off.val + 8)))) ∧
    (input.val.length < off.val + 8 →
      ∃ e, m.read_i64 input off = ok (.Err e) ∧ m.code e = INVALID_DATA) :=
  ⟨(h.read_i64 input off).fits, (h.read_i64 input off).short⟩

/-- `read_i128 input off`: as `read_i16`, with the 16 bytes at `off`. -/
theorem read_i128_checked (h : Refines m) (input : Slice Std.U8) (off : Std.Usize) :
    (off.val + 16 ≤ input.val.length → ∃ x, m.read_i128 input off = ok (.Ok x) ∧
      x.val = signed 128 (leNum (input.val.slice off.val (off.val + 16)))) ∧
    (input.val.length < off.val + 16 →
      ∃ e, m.read_i128 input off = ok (.Err e) ∧ m.code e = INVALID_DATA) :=
  ⟨(h.read_i128 input off).fits, (h.read_i128 input off).short⟩

/-- `read_u192 input off` returns, when the 24 bytes at `off` are inside the input, the
    `U192VNext` whose three limbs are the little-endian values of the bytes `off` to `off + 8`,
    `off + 8` to `off + 16` and `off + 16` to `off + 24`, and `InvalidAccountData` otherwise. -/
theorem read_u192_checked (h : Refines m) (input : Slice Std.U8) (off : Std.Usize) :
    (off.val + 24 ≤ input.val.length → ∃ u, m.read_u192 input off = ok (.Ok u) ∧
      m.limbs u = [leNum ((input.val.slice off.val (off.val + 24)).take 8),
        leNum (((input.val.slice off.val (off.val + 24)).drop 8).take 8),
        leNum ((input.val.slice off.val (off.val + 24)).drop 16)]) ∧
    (input.val.length < off.val + 24 →
      ∃ e, m.read_u192 input off = ok (.Err e) ∧ m.code e = INVALID_DATA) :=
  ⟨(h.read_u192 input off).fits, (h.read_u192 input off).short⟩

/-- An `i16` written by `write_i16` at an offset whose 2 bytes are inside the output is read back
    by `read_i16` at that offset. -/
theorem read_i16_write_i16 (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.I16)
    (hf : off.val + 2 ≤ out.val.length) :
    ∃ out', m.write_i16 out off v = ok (.Ok (), out') ∧ m.read_i16 out' off = ok (.Ok v) := by
  obtain ⟨r, out', hx, hfit, -⟩ := write_i16_puts h out off v
  obtain ⟨hr, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (h.read_i16 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hr], ?_⟩
  rw [hx2, IScalar.eq_of_val_eq (hxv.trans hval)]

/-- An `i64` written by `write_i64` at an offset whose 8 bytes are inside the output is read back
    by `read_i64` at that offset. -/
theorem read_i64_write_i64 (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (v : Std.I64)
    (hf : off.val + 8 ≤ out.val.length) :
    ∃ out', m.write_i64 out off v = ok (.Ok (), out') ∧ m.read_i64 out' off = ok (.Ok v) := by
  obtain ⟨r, out', hx, hfit, -⟩ := write_i64_puts h out off v
  obtain ⟨hr, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (h.read_i64 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hr], ?_⟩
  rw [hx2, IScalar.eq_of_val_eq (hxv.trans hval)]

/-- An `i128` written by `write_i128` at an offset whose 16 bytes are inside the output is read
    back by `read_i128` at that offset. -/
theorem read_i128_write_i128 (h : Refines m) (out : Slice Std.U8) (off : Std.Usize)
    (v : Std.I128) (hf : off.val + 16 ≤ out.val.length) :
    ∃ out', m.write_i128 out off v = ok (.Ok (), out') ∧ m.read_i128 out' off = ok (.Ok v) := by
  obtain ⟨r, out', hx, hfit, -⟩ := write_i128_puts h out off v
  obtain ⟨hr, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (h.read_i128 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hr], ?_⟩
  rw [hx2, IScalar.eq_of_val_eq (hxv.trans hval)]

/-! ## `U192VNext` -/

/-- `write_u192 out off u` returns `Ok` exactly when `off + 24 ≤ out.len()`, and
    `InvalidAccountData` otherwise. -/
theorem write_u192_ok_iff (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (u : m.U192) :
    ∃ r out', m.write_u192 out off u = ok (r, out') ∧
      (r = .Ok () ↔ off.val + 24 ≤ out.val.length) ∧
      ∀ e, r = .Err e → m.code e = INVALID_DATA := by
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (h.limbs_len u)
  obtain ⟨r, out', hx, hiff, herr⟩ := writes_ok_iff (h.write_u192 out off u)
  refine ⟨r, out', hx, hiff.trans ?_, herr⟩
  rw [habc]
  simp only [limbPieces, List.mapIdx_cons, mul_zero, add_zero, zero_add, mul_one, Nat.reduceAdd,
    Nat.reduceMul, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    leBytes_length, forall_eq]
  omega

/-- A `U192VNext` written by `write_u192` at an offset whose 24 bytes are inside the output is
    read back by `read_u192` at that offset: the limbs read are the limbs written. -/
theorem read_u192_write_u192 (h : Refines m) (out : Slice Std.U8) (off : Std.Usize) (u : m.U192)
    (hf : off.val + 24 ≤ out.val.length) :
    ∃ out', m.write_u192 out off u = ok (.Ok (), out') ∧
      ∃ u', m.read_u192 out' off = ok (.Ok u') ∧ m.limbs u' = m.limbs u := by
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (h.limbs_len u)
  have hlt := h.limbs_lt u
  rw [habc] at hlt
  have ha : a < 256 ^ 8 := Nat.lt_of_lt_of_eq (hlt a (by simp)) (by decide)
  have hb : b < 256 ^ 8 := Nat.lt_of_lt_of_eq (hlt b (by simp)) (by decide)
  have hc : c < 256 ^ 8 := Nat.lt_of_lt_of_eq (hlt c (by simp)) (by decide)
  have la := leBytes_length 8 a
  have lb := leBytes_length 8 b
  have lc := leBytes_length 8 c
  obtain ⟨r, out', hx, hv, hr⟩ := h.write_u192 out off u
  have hf' : off.val + 24 ≤ (vals out.val).length := by rw [vals_length]; exact hf
  rw [habc, putAll_limbs hf'] at hv hr
  have hv' : vals out'.val =
      put (vals out.val) off.val (leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c) := hv
  have hw : off.val + (leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c).length ≤
      (vals out.val).length := by
    simp only [List.length_append, la, lb, lc]; omega
  have hl : out'.val.length = out.val.length := by
    rw [← vals_length out'.val, hv', put_length hw, vals_length]
  obtain ⟨u', hx2, hu'⟩ := (h.read_u192 out' off).fits (by rw [hl]; exact hf)
  refine ⟨out', by rw [hx, readR_ok (hr.trans rfl)], u', hx2, ?_⟩
  have hsl : vals (out'.val.slice off.val (off.val + 24)) =
      leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c := by
    have e := put_read hw
    simp only [List.length_append, la, lb, lc] at e
    rw [vals_slice, hv', Nat.add_sub_cancel_left]
    exact e
  have e1 : (leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c).take 8 = leBytes 8 a := by
    rw [List.append_assoc, List.take_left' la]
  have e2 : ((leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c).drop 8).take 8 = leBytes 8 b := by
    rw [List.append_assoc, List.drop_left' la, List.take_left' lb]
  have e3 : (leBytes 8 a ++ leBytes 8 b ++ leBytes 8 c).drop 16 = leBytes 8 c :=
    List.drop_left' (by simp [la, lb])
  rw [hu', habc]
  simp only [leNum_eq, vals_take, vals_drop, hsl]
  rw [e1, e2, e3, leValue_leBytes_of_lt ha, leValue_leBytes_of_lt hb, leValue_leBytes_of_lt hc]

/-- `U192VNext::is_zero` returns (never panics) `true` exactly when the three limbs are zero. -/
theorem u192_is_zero_iff (h : Refines m) (u : m.U192) :
    ∃ z, m.u192_is_zero u = ok z ∧ (z = true ↔ m.limbs u = [0, 0, 0]) := by
  obtain ⟨a, b, c, habc⟩ := List.length_eq_three.mp (h.limbs_len u)
  refine ⟨_, h.u192_is_zero u, ?_⟩
  rw [habc]
  simp

/-! ## Header and prefix -/

/-- `encode_header out magic domain bump` returns `Ok` exactly when `out` has at least 11 bytes,
    and `InvalidAccountData` otherwise. -/
theorem encode_header_ok_iff (h : Refines m) (out : Slice Std.U8) (magic : Array Std.U8 8#usize)
    (d b : Std.U8) :
    ∃ r out', m.encode_header out magic d b = ok (r, out') ∧
      (r = .Ok () ↔ 11 ≤ out.val.length) ∧ ∀ e, r = .Err e → m.code e = INVALID_DATA := by
  have hm : (vals magic.val).length = 8 := by rw [vals_length]; exact magic.property
  obtain ⟨r, out', hx, hiff, herr⟩ := writes_ok_iff (h.encode_header out magic d b)
  refine ⟨r, out', hx, hiff.trans ?_, herr⟩
  simp [headerPieces, hm]
  omega

/-- `encode_header out magic domain bump` on an output of at least 11 bytes returns `Ok`: the
    first 11 bytes of the output are the magic, the layout version 1, the domain and the bump,
    the other bytes are those of `out`, and `decode_header` accepts the output with its length
    and the same magic. -/
theorem decode_header_encode_header (h : Refines m) (out : Slice Std.U8)
    (magic : Array Std.U8 8#usize) (d b : Std.U8) (hf : 11 ≤ out.val.length) :
    ∃ out', m.encode_header out magic d b = ok (.Ok (), out') ∧
      vals (out'.val.take 11) = vals magic.val ++ [1, d.val, b.val] ∧ Keeps out out' 0 11 ∧
      ∀ len : Std.Usize, len.val = out.val.length →
        m.decode_header out' len magic = ok (.Ok ()) := by
  have hm : (vals magic.val).length = 8 := by rw [vals_length]; exact magic.property
  have hf' : 11 ≤ (vals out.val).length := by rw [vals_length]; exact hf
  obtain ⟨r, out', hx, hv, hr⟩ := h.encode_header out magic d b
  rw [putAll_header hm hf'] at hv hr
  have hv' : vals out'.val =
      put (vals out.val) 0 (vals magic.val ++ [1] ++ [d.val] ++ [b.val]) := hv
  have hW : (vals magic.val ++ [1] ++ [d.val] ++ [b.val]).length = 11 := by simp [hm]
  have hw : 0 + (vals magic.val ++ [1] ++ [d.val] ++ [b.val]).length ≤ out.val.length := by
    rw [hW]; omega
  have hk := keeps_of_put hv' hw
  rw [hW] at hk
  have hs : ∀ n, n ≤ 11 → (vals out'.val).take n =
      (vals magic.val ++ [1] ++ [d.val] ++ [b.val]).take n := by
    intro n hn
    have e := put_slice (out := vals out.val) (o := 0) (a := 0) (b := n)
      (w := vals magic.val ++ [1] ++ [d.val] ++ [b.val]) (by rw [hW]; omega) (Nat.zero_le _)
      (by rw [hW]; exact hn)
    simp only [Nat.zero_add, Nat.sub_zero, List.drop_zero] at e
    rw [hv', e]
  have h11 : vals (out'.val.take 11) = vals magic.val ++ [1, d.val, b.val] := by
    rw [vals_take, hs 11 (Nat.le_refl _), List.take_of_length_le (by rw [hW])]
    simp
  have h9 : (vals out'.val).take 9 = vals magic.val ++ [1] := by
    rw [hs 9 (by decide), List.append_assoc (vals magic.val ++ [1]) [d.val] [b.val],
      List.take_left' (by simp [hm])]
  refine ⟨out', by rw [hx, readR_ok (hr.trans rfl)], h11, hk, fun len hlen => ?_⟩
  obtain ⟨r2, hx2, hr2⟩ := h.decode_header out' len magic
  have hdec : decodeHeader (vals out'.val) len.val (vals magic.val) = .ok () := by
    unfold decodeHeader
    exact ite_eq_left ⟨by rw [vals_length, hk.1, hlen], h9⟩
  rw [hx2, readR_ok (hr2.trans hdec)]

/-- `encode_prefix out market incarnation descriptor hash` returns `Ok` exactly when `out` has at
    least 120 bytes, and `InvalidAccountData` otherwise. -/
theorem encode_prefix_ok_iff (h : Refines m) (out : Slice Std.U8)
    (market : Array Std.U8 32#usize) (inc : Std.U64) (desc hash : Array Std.U8 32#usize) :
    ∃ r out', m.encode_prefix out market inc desc hash = ok (r, out') ∧
      (r = .Ok () ↔ 120 ≤ out.val.length) ∧ ∀ e, r = .Err e → m.code e = INVALID_DATA := by
  have h1 : (vals market.val).length = 32 := by rw [vals_length]; exact market.property
  have h2 : (vals desc.val).length = 32 := by rw [vals_length]; exact desc.property
  have h3 : (vals hash.val).length = 32 := by rw [vals_length]; exact hash.property
  obtain ⟨r, out', hx, hiff, herr⟩ := writes_ok_iff (h.encode_prefix out market inc desc hash)
  refine ⟨r, out', hx, hiff.trans ?_, herr⟩
  simp only [prefixPieces, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, h1,
    Nat.reduceAdd, leBytes_length, h2, forall_eq, h3]
  omega

/-- `encode_prefix out market incarnation descriptor hash` on an output of at least 120 bytes
    returns `Ok`: the bytes 16 to 120 of the output are the market, the 8 little-endian bytes of
    the incarnation, the descriptor and its hash, and the other bytes are those of `out`. -/
theorem encode_prefix_puts (h : Refines m) (out : Slice Std.U8) (market : Array Std.U8 32#usize)
    (inc : Std.U64) (desc hash : Array Std.U8 32#usize) (hf : 120 ≤ out.val.length) :
    ∃ out', m.encode_prefix out market inc desc hash = ok (.Ok (), out') ∧
      vals (out'.val.slice 16 120) =
        vals market.val ++ leBytes 8 inc.val ++ vals desc.val ++ vals hash.val ∧
      Keeps out out' 16 104 := by
  have h1 : (vals market.val).length = 32 := by rw [vals_length]; exact market.property
  have h2 : (vals desc.val).length = 32 := by rw [vals_length]; exact desc.property
  have h3 : (vals hash.val).length = 32 := by rw [vals_length]; exact hash.property
  have hf' : 120 ≤ (vals out.val).length := by rw [vals_length]; exact hf
  obtain ⟨r, out', hx, hv, hr⟩ := h.encode_prefix out market inc desc hash
  rw [putAll_prefix h1 h2 h3 hf'] at hv hr
  have hv' : vals out'.val = put (vals out.val) 16
      (vals market.val ++ leBytes 8 inc.val ++ vals desc.val ++ vals hash.val) := hv
  have hW : (vals market.val ++ leBytes 8 inc.val ++ vals desc.val ++ vals hash.val).length =
      104 := by
    simp [h1, h2, h3, leBytes_length]
  have hw : 16 + (vals market.val ++ leBytes 8 inc.val ++ vals desc.val ++
      vals hash.val).length ≤ out.val.length := by
    rw [hW]; omega
  have hk := keeps_of_put hv' hw
  rw [hW] at hk
  refine ⟨out', by rw [hx, readR_ok (hr.trans rfl)], ?_, hk⟩
  have e := put_read (out := vals out.val) (off := 16)
    (w := vals market.val ++ leBytes 8 inc.val ++ vals desc.val ++ vals hash.val)
    (by rw [hW, vals_length]; omega)
  rw [hW] at e
  rw [vals_slice, hv']
  exact e

/-! ## Checks -/

/-- A check whose answer reads as `Ok` on the condition `c` and `InvalidAccountData` otherwise
    returns `Ok(())` exactly on `c`, and otherwise an error whose code is `InvalidAccountData`. -/
theorem refines_check {E : Type} {code : E → Nat} {x : Result (core.result.Result Unit E)}
    {f : Unit → Unit} {c d : Prop} [Decidable c]
    (hx : Interface.Refines code x f (if c then .ok () else .error INVALID_DATA)) (hcd : c ↔ d) :
    ∃ r, x = ok r ∧ (r = .Ok () ↔ d) ∧ ∀ e, r = .Err e → code e = INVALID_DATA := by
  obtain ⟨r, hx, hr⟩ := hx
  refine ⟨r, hx, ?_⟩
  by_cases hc : c
  · rw [ite_eq_left hc] at hr
    have hr' := readR_ok hr
    subst hr'
    exact ⟨⟨fun _ => hcd.mp hc, fun _ => rfl⟩, fun e he => nomatch he⟩
  · rw [ite_eq_right hc] at hr
    obtain ⟨e, he, hce⟩ := readR_err hr
    subst he
    refine ⟨⟨fun h' => (nomatch h'), fun h' => absurd (hcd.mpr h') hc⟩, fun e' he' => ?_⟩
    cases he'
    exact hce

/-- The first 9 byte values of `l` are those of `m` (8 bytes) and `v` exactly when the first 8
    bytes of `l` are `m` and its byte 8 is `v`. -/
theorem take9_iff (l m : List Std.U8) (hm : m.length = 8) (v : Std.U8) :
    (vals l).take 9 = vals m ++ [v.val] ↔ l.take 8 = m ∧ l[8]? = some v := by
  have e : (vals l).take 9 = vals m ++ [v.val] ↔ l.take 9 = m ++ [v] := by
    rw [← vals_take]
    constructor
    · intro h; apply vals_inj; simpa [vals] using h
    · intro h; rw [h]; simp [vals]
  rw [e]
  constructor
  · intro h
    constructor
    · have h1 := congrArg (List.take 8) h
      rw [List.take_take, List.take_left' hm] at h1
      simpa using h1
    · have h1 := congrArg (fun x => x[8]?) h
      simp only [List.getElem?_take] at h1
      rw [ite_eq_left (by decide)] at h1
      rw [h1, List.getElem?_append_right (by omega), hm]
      rfl
  · rintro ⟨h1, h2⟩
    rw [List.take_add_one, h1, h2]
    rfl

/-- The byte values of `l` are all zero exactly when every byte of `l` is zero. -/
theorem all_zero_iff (l : List Std.U8) : (vals l).all (· == 0) = true ↔ ∀ x ∈ l, x = 0#u8 := by
  simp only [vals, List.all_map, List.all_eq_true, Function.comp_def, beq_iff_eq]
  constructor
  · intro h x hx
    exact UScalar.eq_of_val_eq (h x hx)
  · intro h x hx
    rw [h x hx]
    rfl

/-- `decode_header input len magic` returns `Ok` exactly when the input has `len` bytes, its
    first 8 bytes are the magic and its byte 8 is the layout version 1, and `InvalidAccountData`
    otherwise. -/
theorem decode_header_iff (h : Refines m) (input : Slice Std.U8) (len : Std.Usize)
    (magic : Array Std.U8 8#usize) :
    ∃ r, m.decode_header input len magic = ok r ∧
      (r = .Ok () ↔ input.val.length = len.val ∧ input.val.take 8 = magic.val ∧
        input.val[8]? = some 1#u8) ∧
      ∀ e, r = .Err e → m.code e = INVALID_DATA := by
  have hm : magic.val.length = 8 := magic.property
  refine refines_check (h.decode_header input len magic) ?_
  rw [vals_length, ← take9_iff input.val magic.val hm 1#u8]
  rfl

/-- `require_zero input start end` returns `Ok` exactly when `start ≤ end ≤ input.len()` and the
    bytes from `start` to `end` are all zero, and `InvalidAccountData` otherwise. -/
theorem require_zero_iff (h : Refines m) (input : Slice Std.U8) (a b : Std.Usize) :
    ∃ r, m.require_zero input a b = ok r ∧
      (r = .Ok () ↔ a.val ≤ b.val ∧ b.val ≤ input.val.length ∧
        ∀ x ∈ input.val.slice a.val b.val, x = 0#u8) ∧
      ∀ e, r = .Err e → m.code e = INVALID_DATA := by
  refine refines_check (h.require_zero input a b) ?_
  rw [vals_length, ← vals_slice, all_zero_iff]

/-! ## With the readers of `Interface/AccountsRead.lean` -/

/-- A `u16` written by `write_u16` at an offset whose 2 bytes are inside the output is read back
    by `read_u16` at that offset. -/
theorem read_u16_write_u16 (h : Refines m) {r : Interface.AccountsRead.Model}
    (hr : Interface.AccountsRead.Refines r) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U16)
    (hf : off.val + 2 ≤ out.val.length) :
    ∃ out', m.write_u16 out off v = ok (.Ok (), out') ∧ r.read_u16 out' off = ok (.Ok v) := by
  obtain ⟨res, out', hx, hfit, -⟩ := write_u16_puts h out off v
  obtain ⟨hres, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (hr.read_u16 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hres], ?_⟩
  rw [hx2, UScalar.eq_of_val_eq (hxv.trans hval)]

/-- A `u32` written by `write_u32` at an offset whose 4 bytes are inside the output is read back
    by `read_u32` at that offset. -/
theorem read_u32_write_u32 (h : Refines m) {r : Interface.AccountsRead.Model}
    (hr : Interface.AccountsRead.Refines r) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U32)
    (hf : off.val + 4 ≤ out.val.length) :
    ∃ out', m.write_u32 out off v = ok (.Ok (), out') ∧ r.read_u32 out' off = ok (.Ok v) := by
  obtain ⟨res, out', hx, hfit, -⟩ := write_u32_puts h out off v
  obtain ⟨hres, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (hr.read_u32 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hres], ?_⟩
  rw [hx2, UScalar.eq_of_val_eq (hxv.trans hval)]

/-- A `u64` written by `write_u64` at an offset whose 8 bytes are inside the output is read back
    by `read_u64` at that offset. -/
theorem read_u64_write_u64 (h : Refines m) {r : Interface.AccountsRead.Model}
    (hr : Interface.AccountsRead.Refines r) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U64)
    (hf : off.val + 8 ≤ out.val.length) :
    ∃ out', m.write_u64 out off v = ok (.Ok (), out') ∧ r.read_u64 out' off = ok (.Ok v) := by
  obtain ⟨res, out', hx, hfit, -⟩ := write_u64_puts h out off v
  obtain ⟨hres, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (hr.read_u64 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hres], ?_⟩
  rw [hx2, UScalar.eq_of_val_eq (hxv.trans hval)]

/-- A `u128` written by `write_u128` at an offset whose 16 bytes are inside the output is read
    back by `read_u128` at that offset. -/
theorem read_u128_write_u128 (h : Refines m) {r : Interface.AccountsRead.Model}
    (hr : Interface.AccountsRead.Refines r) (out : Slice Std.U8) (off : Std.Usize) (v : Std.U128)
    (hf : off.val + 16 ≤ out.val.length) :
    ∃ out', m.write_u128 out off v = ok (.Ok (), out') ∧ r.read_u128 out' off = ok (.Ok v) := by
  obtain ⟨res, out', hx, hfit, -⟩ := write_u128_puts h out off v
  obtain ⟨hres, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (hr.read_u128 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hres], ?_⟩
  rw [hx2, UScalar.eq_of_val_eq (hxv.trans hval)]

/-- 32 bytes written by `write_array32` at an offset whose 32 bytes are inside the output are
    read back by `read_array32` at that offset. -/
theorem read_array32_write_array32 (h : Refines m) {r : Interface.AccountsRead.Model}
    (hr : Interface.AccountsRead.Refines r) (out : Slice Std.U8) (off : Std.Usize)
    (v : Array Std.U8 32#usize) (hf : off.val + 32 ≤ out.val.length) :
    ∃ out', m.write_array32 out off v = ok (.Ok (), out') ∧
      r.read_array32 out' off = ok (.Ok v) := by
  obtain ⟨res, out', hx, hfit, -⟩ := write_array32_puts h out off v
  obtain ⟨hres, hval, hk⟩ := hfit hf
  obtain ⟨x, hx2, hxv⟩ := (hr.read_array32 out' off).fits (by rw [hk.1]; exact hf)
  refine ⟨out', by rw [hx, hres], ?_⟩
  rw [hx2, Aeneas.Std.Array.ext x v (hxv.trans hval)]

/-- Bytes written by `write_bytes` at an offset where they are inside the output are read back by
    `read_bytes` of their length at that offset. -/
theorem read_bytes_write_bytes (h : Refines m) {r : Interface.AccountsRead.Model}
    (hr : Interface.AccountsRead.Refines r) (out : Slice Std.U8) (off : Std.Usize)
    (v : Slice Std.U8) (N : Std.Usize) (hN : N.val = v.val.length)
    (hf : off.val + v.val.length ≤ out.val.length) :
    ∃ out', m.write_bytes out off v = ok (.Ok (), out') ∧
      ∃ a, r.read_bytes N out' off = ok (.Ok a) ∧ a.val = v.val := by
  obtain ⟨res, out', hx, hfit, -⟩ := write_bytes_puts h out off v
  obtain ⟨hres, hval, hk⟩ := hfit hf
  obtain ⟨a, hx2, hav⟩ := (hr.read_bytes N out' off).fits (by rw [hk.1, hN]; exact hf)
  refine ⟨out', by rw [hx, hres], a, hx2, ?_⟩
  rw [hN] at hav
  exact hav.trans hval

end Headline.AccountsWrite
