/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleAdmit
public import Interface.Stop

/-!
# `zero` and `canonical_ticker` on every input

`Interface.OracleAdmit.Refines` states `zero` (`oracle/admission.rs:237` under programs/engine/src,
program commit 5b65de6c) when `offset + len` is at most `usize::MAX`, and `canonical_ticker`
(`oracle/admission.rs:243`) on the accounts of at least 325 bytes. `Stops` gives their outcome on
the other inputs: `zero` fails with `integerOverflow` at `offset + len`; on a shorter account,
`canonical_ticker` has the outcome of `tickerOkTotal`: `panic` at a range index past the end,
`arrayOutOfBounds` at the read of byte 313, or the answer `false`. Each `…_total` theorem joins
the two into one statement for every input.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleAdmitTotal
open Interface.OracleAdmit

/-- `zero` on every offset and length: `integerOverflow` when `off + w` is above `usizeMax`. -/
def zeroTotal (usizeMax : Nat) (l : List Std.U8) (off w : Nat) : Except RealSpec.Stop Bool :=
  if usizeMax < off + w then .error .integerOverflow
  else .ok (decide (off + w ≤ l.length) && (l.slice off (off + w)).all (fun x => decide (x = 0#u8)))

/-- `canonical_ticker` on every account: `tickerOk` from 325 bytes on. Below: `panic` at
    `data[12..16]` under 16 bytes; `false` for kind 0 (the range 313..325 is not inside the data)
    and for the kinds other than 0 and 1; for kind 1, `arrayOutOfBounds` at `data[313]` up to 313
    bytes, then `panic` at the first range past the end, or `false` when the `n` bytes at 314 are
    not all letters or digits. -/
def tickerOkTotal (l : List Std.U8) : Except RealSpec.Stop Bool :=
  if 325 ≤ l.length then .ok (tickerOk l)
  else if l.length < 16 then .error .panic
  else if leNum (l.slice 12 16) = 0 then .ok false
  else if leNum (l.slice 12 16) = 1 then
    (if l.length ≤ 313 then .error .arrayOutOfBounds
    else if 1 ≤ (l[313]!).val ∧ (l[313]!).val ≤ 11 then
      (if l.length < 314 + (l[313]!).val then .error .panic
      else if (l.slice 314 (314 + (l[313]!).val)).all tickerChar then .error .panic
      else .ok false)
    else .error .panic)
  else .ok false

/-- Up to `usizeMax`, `zeroTotal` is the answer of `Interface.OracleAdmit.Refines.zero`. -/
theorem zeroTotal_of_le {usizeMax : Nat} {l : List Std.U8} {off w : Nat}
    (h : off + w ≤ usizeMax) :
    zeroTotal usizeMax l off w = .ok (decide (off + w ≤ l.length) &&
      (l.slice off (off + w)).all (fun x => decide (x = 0#u8))) := by
  simp only [zeroTotal, show ¬ usizeMax < off + w by omega, ↓reduceIte]

/-- From 325 bytes on, `tickerOkTotal` is `tickerOk`. -/
theorem tickerOkTotal_of_le {l : List Std.U8} (h : 325 ≤ l.length) :
    tickerOkTotal l = .ok (tickerOk l) := by
  simp only [tickerOkTotal, h, ↓reduceIte]

/-- An offset and a length whose sum is above the bound stop. -/
theorem zeroTotal_overflow : zeroTotal 10 [] 6 5 = .error .integerOverflow := rfl

/-- The empty account stops at `data[12..16]`. -/
theorem tickerOkTotal_empty : tickerOkTotal [] = .error .panic := rfl

/-- `zero` with `off + w` above `usize::MAX`: `integerOverflow`; `canonical_ticker` on an account
    shorter than 325 bytes: the outcome of `tickerOkTotal`. -/
structure Stops (m : Interface.OracleAdmit.Model) : Prop where
  zero : ∀ (data : Slice Std.U8) (off w : Std.Usize), Usize.max < off.val + w.val →
    m.zero data off w = fail .integerOverflow
  canonical_ticker : ∀ data : Slice Std.U8, data.val.length < 325 →
    Outcome id (m.canonical_ticker data) (tickerOkTotal data.val)

/-- `zero` on every input. -/
theorem zero_total {m : Interface.OracleAdmit.Model} (h : Interface.OracleAdmit.Refines m)
    (t : Stops m) (data : Slice Std.U8) (off w : Std.Usize) :
    Outcome id (m.zero data off w) (zeroTotal Usize.max data.val off.val w.val) := by
  by_cases ho : Usize.max < off.val + w.val
  · rw [show zeroTotal Usize.max data.val off.val w.val = .error .integerOverflow by
      simp only [zeroTotal, ho, ↓reduceIte]]
    exact t.zero data off w ho
  · rw [zeroTotal_of_le (by omega)]
    exact ⟨_, h.zero data off w (by omega), rfl⟩

/-- `canonical_ticker` on every input. -/
theorem canonical_ticker_total {m : Interface.OracleAdmit.Model}
    (h : Interface.OracleAdmit.Refines m) (t : Stops m) (data : Slice Std.U8) :
    Outcome id (m.canonical_ticker data) (tickerOkTotal data.val) := by
  by_cases hl : 325 ≤ data.val.length
  · rw [tickerOkTotal_of_le hl]
    exact ⟨_, h.canonical_ticker data hl, rfl⟩
  · exact t.canonical_ticker data (by omega)

end Interface.OracleAdmitTotal
