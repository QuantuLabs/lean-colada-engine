/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CrossM
public import Props.CrossM

/-!
# Headline theorems on the eight extracted cross collateral moves

Headline theorems on the eight extracted cross collateral moves (programs/engine at commit
d8a4d29f), from `Interface.CrossM` and the properties in `Props/CrossM.lean`, on every input:
what a call that returns accounts requires and writes; the collateral each move keeps or
moves; the principal move and the sweep under their conditions; and each refusal with its
condition and its code.

Rust source: `cross.rs` under `programs/engine/src` at commit d8a4d29f, as `Interface.CrossM` gives
it.

The theorems take the `Refines` statements of `Interface.CrossM` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrossM
open Interface.CrossM Spec.CrossM

/-- A call refused with the code `c`: it returns an error whose code is `c`. -/
def Refuses (m : Model) {α : Type} (x : Result (core.result.Result α m.E)) (c : Nat) : Prop :=
  ∃ e, x = ok (.Err e) ∧ m.code e = c

variable {m : Model}

/-! ## Encodings and refusals -/

/-- A bucket returned after its encoding is the bucket encoded. -/
theorem encB_ok {c c' : m.B} (h : m.encB c' = ok (.Ok c)) : c = c' := by
  unfold Model.encB at h
  cases hx : m.encodeB c' with
  | ret v =>
    rw [hx, bind_tc_ok] at h
    cases v with
    | Ok w =>
      dsimp only at h
      have hq := Result.ok_injective h
      injection hq with hq
      exact hq.symm
    | Err e => cases Result.ok_injective h
  | vis i k' => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

/-- An allocation returned after its encoding is the allocation encoded. -/
theorem encA_ok {c c' : m.A} (h : m.encA c' = ok (.Ok c)) : c = c' := by
  unfold Model.encA at h
  cases hx : m.encodeA c' with
  | ret v =>
    rw [hx, bind_tc_ok] at h
    cases v with
    | Ok w =>
      dsimp only at h
      have hq := Result.ok_injective h
      injection hq with hq
      exact hq.symm
    | Err e => cases Result.ok_injective h
  | vis i k' => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

/-- A bucket and an allocation returned after their encodings are the ones encoded. -/
theorem encBA_ok {cb cb' : m.B} {ca ca' : m.A} (h : m.encBA cb ca = ok (.Ok (cb', ca'))) :
    cb' = cb ∧ ca' = ca := by
  unfold Model.encBA at h
  cases hx : m.encodeB cb with
  | ret v =>
    rw [hx, bind_tc_ok] at h
    cases v with
    | Ok w =>
      dsimp only at h
      cases hy : m.encodeA ca with
      | ret u =>
        rw [hy, bind_tc_ok] at h
        cases u with
        | Ok z =>
          dsimp only at h
          have hq := Result.ok_injective h
          injection hq with hq
          injection hq with h1 h2
          exact ⟨h1.symm, h2.symm⟩
        | Err e => cases Result.ok_injective h
      | vis i k' => rw [hy, bind_tc_vis] at h; exact absurd h vis_not_ok
      | div => rw [hy, bind_tc_div] at h; exact absurd h div_not_ok
    | Err e => cases Result.ok_injective h
  | vis i k' => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

theorem refusesB {b : m.B} {x : Result (core.result.Result m.B m.E)}
    {s : Except Nat (Step Bucket)} {c : Nat} (ha : m.AnsB b x s) (hs : s = .error c) :
    Refuses m x c := by
  subst hs; exact ha

theorem refusesA {a : m.A} {x : Result (core.result.Result m.A m.E)}
    {s : Except Nat (Step Alloc)} {c : Nat} (ha : m.AnsA a x s) (hs : s = .error c) :
    Refuses m x c := by
  subst hs; exact ha

theorem refusesBA {b : m.B} {a : m.A} {x : Result (core.result.Result (m.B × m.A) m.E)}
    {s : Except Nat (Step (Bucket × Alloc))} {c : Nat} (ha : m.AnsBA b a x s)
    (hs : s = .error c) : Refuses m x c := by
  subst hs; exact ha

/-! ## Principal: deposit and withdrawal -/

/-- What a principal move that returns a bucket requires and writes: the amount is not 0, the
    expected sequence and revision are the stored ones, a withdrawal is at most the free atoms;
    the bucket returned holds the free atoms down (withdrawal) or up (deposit) by the amount, the
    same deployed basis, the sequence and the revision up by 1, and the other fields of the
    input. -/
theorem principal_result (h : Refines m) {b c : m.B} {amount s r : Std.U64} {w : Bool}
    (hx : m.principal b amount s r w = ok (.Ok c)) :
    amount.val ≠ 0 ∧ (m.bucket b).sequence = s.val ∧ (m.bucket b).revision = r.val ∧
      (w = true → amount.val ≤ (m.bucket b).free) ∧
      m.bucket c = { m.bucket b with
        free := if w then (m.bucket b).free - amount.val else (m.bucket b).free + amount.val,
        sequence := (m.bucket b).sequence + 1, revision := (m.bucket b).revision + 1 } ∧
      m.keepB c = m.keepB b := by
  have ha := h.principal b amount s r w
  cases hs : principal (m.bucket b) amount.val s.val r.val w with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    obtain ⟨h0, h1, h2, h3, -, -, -, rfl⟩ := principal_ok hs
    rw [hs] at ha
    obtain ⟨c', hc1, hc2, hc3⟩ := ha
    rw [hx] at hc3
    obtain rfl := encB_ok hc3.symm
    exact ⟨h0, h1, h2, h3, hc1, hc2⟩

/-- A deposit that returns a bucket adds exactly the amount to the free atoms and keeps the
    deployed basis. -/
theorem principal_deposit (h : Refines m) {b c : m.B} {amount s r : Std.U64}
    (hx : m.principal b amount s r false = ok (.Ok c)) :
    (m.bucket c).free = (m.bucket b).free + amount.val ∧
      (m.bucket c).deployed = (m.bucket b).deployed := by
  obtain ⟨-, -, -, -, hc, -⟩ := principal_result h hx
  rw [hc]; exact ⟨rfl, rfl⟩

/-- A withdrawal that returns a bucket takes exactly the amount out of the free atoms (which held
    at least the amount) and keeps the deployed basis. -/
theorem principal_withdraw (h : Refines m) {b c : m.B} {amount s r : Std.U64}
    (hx : m.principal b amount s r true = ok (.Ok c)) :
    amount.val ≤ (m.bucket b).free ∧ (m.bucket c).free + amount.val = (m.bucket b).free ∧
      (m.bucket c).deployed = (m.bucket b).deployed := by
  obtain ⟨-, -, -, h3, hc, -⟩ := principal_result h hx
  have h4 := h3 rfl
  rw [hc]
  refine ⟨h4, ?_, rfl⟩
  show (m.bucket b).free - amount.val + amount.val = (m.bucket b).free
  omega

/-- A principal move whose amount is not 0, whose expected sequence and revision are the stored
    ones, within the free atoms (withdrawal) or `u64::MAX` (deposit), with the sequence and the
    revision below `u64::MAX`, returns the encoding of the bucket that `principal_result`
    describes. -/
theorem principal_accepts (h : Refines m) (b : m.B) {amount s r : Std.U64} (w : Bool)
    (h0 : amount.val ≠ 0) (h1 : (m.bucket b).sequence = s.val)
    (h2 : (m.bucket b).revision = r.val) (h3 : w = true → amount.val ≤ (m.bucket b).free)
    (h4 : w = false → (m.bucket b).free + amount.val ≤ U64_MAX)
    (h5 : (m.bucket b).sequence + 1 ≤ U64_MAX) (h6 : (m.bucket b).revision + 1 ≤ U64_MAX) :
    ∃ c, m.bucket c = { m.bucket b with
        free := if w then (m.bucket b).free - amount.val else (m.bucket b).free + amount.val,
        sequence := (m.bucket b).sequence + 1, revision := (m.bucket b).revision + 1 } ∧
      m.keepB c = m.keepB b ∧ m.principal b amount s r w = m.encB c := by
  have ha := h.principal b amount s r w
  rw [principal_write h0 h1 h2 h3 h4 h5 h6] at ha
  exact ha

/-- A principal move of 0 atoms is refused with `InvalidInstructionData`. -/
theorem principal_refused_zero (h : Refines m) (b : m.B) {amount : Std.U64} (s r : Std.U64)
    (w : Bool) (h0 : amount.val = 0) :
    Refuses m (m.principal b amount s r w) INVALID_INSTRUCTION_DATA :=
  refusesB (h.principal b amount s r w) (by rw [principal, ite_eq_left h0])

/-- A principal move whose expected sequence or revision is not the stored one is refused with
    `StateVersionMismatch`. -/
theorem principal_refused_version (h : Refines m) (b : m.B) {amount s r : Std.U64} (w : Bool)
    (h0 : amount.val ≠ 0)
    (h1 : (m.bucket b).sequence ≠ s.val ∨ (m.bucket b).revision ≠ r.val) :
    Refuses m (m.principal b amount s r w) STATE_VERSION_MISMATCH :=
  refusesB (h.principal b amount s r w) (by rw [principal, ite_eq_right h0, ite_eq_left h1])

/-- A withdrawal above the free atoms is refused with `InsufficientBalance`. -/
theorem principal_refused_balance (h : Refines m) (b : m.B) {amount s r : Std.U64}
    (h0 : amount.val ≠ 0) (h1 : (m.bucket b).sequence = s.val)
    (h2 : (m.bucket b).revision = r.val) (h3 : (m.bucket b).free < amount.val) :
    Refuses m (m.principal b amount s r true) INSUFFICIENT_BALANCE :=
  refusesB (h.principal b amount s r true) (by
    rw [principal, ite_eq_right h0, ite_eq_right (not_ne_or h1 h2),
      ite_eq_left (show true = true ∧ (m.bucket b).free < amount.val from ⟨rfl, h3⟩)])

/-- A deposit that takes the free atoms past `u64::MAX` is refused with `Overflow`. -/
theorem principal_refused_deposit_overflow (h : Refines m) (b : m.B) {amount s r : Std.U64}
    (h0 : amount.val ≠ 0) (h1 : (m.bucket b).sequence = s.val)
    (h2 : (m.bucket b).revision = r.val) (h3 : U64_MAX < (m.bucket b).free + amount.val) :
    Refuses m (m.principal b amount s r false) OVERFLOW :=
  refusesB (h.principal b amount s r false) (by
    rw [principal, ite_eq_right h0, ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ (false = true ∧ (m.bucket b).free < amount.val) from
        fun hc => absurd hc.1 (by decide)),
      ite_eq_left (show false = false ∧ U64_MAX < (m.bucket b).free + amount.val from
        ⟨rfl, h3⟩)])

/-- A principal move that would take the sequence or the revision past `u64::MAX` is refused with
    `Overflow`. -/
theorem principal_refused_counter_overflow (h : Refines m) (b : m.B) {amount s r : Std.U64}
    (w : Bool) (h0 : amount.val ≠ 0) (h1 : (m.bucket b).sequence = s.val)
    (h2 : (m.bucket b).revision = r.val) (h3 : w = true → amount.val ≤ (m.bucket b).free)
    (h4 : w = false → (m.bucket b).free + amount.val ≤ U64_MAX)
    (h5 : U64_MAX < (m.bucket b).sequence + 1 ∨ U64_MAX < (m.bucket b).revision + 1) :
    Refuses m (m.principal b amount s r w) OVERFLOW :=
  refusesB (h.principal b amount s r w) (by
    rw [principal, ite_eq_right h0, ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ (w = true ∧ (m.bucket b).free < amount.val) from
        fun hc => Nat.not_lt.2 (h3 hc.1) hc.2),
      ite_eq_right (show ¬ (w = false ∧ U64_MAX < (m.bucket b).free + amount.val) from
        fun hc => Nat.not_lt.2 (h4 hc.1) hc.2),
      ite_eq_left h5])

/-! ## Fund -/

/-- What a funding that returns accounts requires and writes: the expected revisions are the
    stored ones, the allocation is one the funding accepts, the basis and the margin are not 0,
    the margin is at most the basis and the basis at most the free atoms; the bucket moves the
    basis from its free atoms to its deployed basis with its revision up by 1; the allocation
    becomes `Active` with the basis and the margin added (increase) or set (otherwise), nothing
    returnable and its revision up by 1; the other fields are those of the inputs. -/
theorem fund_result (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea f q : Std.U64}
    {inc : Bool} (hx : m.fund b a eb ea f q inc = ok (.Ok (cb, ca))) :
    (m.bucket b).revision = eb.val ∧ (m.alloc a).revision = ea.val ∧
      FundAccepts (m.alloc a) inc ∧ f.val ≠ 0 ∧ q.val ≠ 0 ∧ q.val ≤ f.val ∧
      f.val ≤ (m.bucket b).free ∧
      m.bucket cb = { m.bucket b with
        free := (m.bucket b).free - f.val, deployed := (m.bucket b).deployed + f.val,
        revision := (m.bucket b).revision + 1 } ∧
      m.alloc ca = {
        status := .active, funded := (if inc then (m.alloc a).funded else 0) + f.val,
        required := (if inc then (m.alloc a).required else 0) + q.val, returnable := 0,
        revision := (m.alloc a).revision + 1 } ∧
      m.keepB cb = m.keepB b ∧ m.keepA ca = m.keepA a := by
  have ha := h.fund b a eb ea f q inc
  cases hs : fund (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val inc with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, -, -, rfl⟩ := fund_ok hs
    rw [hs] at ha
    obtain ⟨cb', ca', hb1, hb2, ha1, ha2, hc⟩ := ha
    rw [hx] at hc
    obtain ⟨rfl, rfl⟩ := encBA_ok hc.symm
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hb1, ha1, hb2, ha2⟩

/-- A funding keeps the bucket's collateral (free plus deployed atoms) and adds the basis to the
    deployed basis. -/
theorem fund_conserves (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea f q : Std.U64}
    {inc : Bool} (hx : m.fund b a eb ea f q inc = ok (.Ok (cb, ca))) :
    (m.bucket cb).free + (m.bucket cb).deployed = (m.bucket b).free + (m.bucket b).deployed ∧
      (m.bucket cb).deployed = (m.bucket b).deployed + f.val := by
  obtain ⟨-, -, -, -, -, -, h7, hb, -⟩ := fund_result h hx
  rw [hb]; dsimp only; constructor <;> omega

/-- A funding whose expected bucket or allocation revision is not the stored one is refused with
    `StateVersionMismatch`. -/
theorem fund_refused_version (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (f q : Std.U64) (inc : Bool)
    (h1 : (m.bucket b).revision ≠ eb.val ∨ (m.alloc a).revision ≠ ea.val) :
    Refuses m (m.fund b a eb ea f q inc) STATE_VERSION_MISMATCH :=
  refusesBA (h.fund b a eb ea f q inc) (by rw [fund, ite_eq_left h1])

/-- A funding of an allocation it does not accept, or of a basis or a margin of 0, or of a margin
    above the basis, is refused with `CollateralAllocationMismatch`. -/
theorem fund_refused_shape (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    {inc : Bool} (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : ¬ FundAccepts (m.alloc a) inc ∨ f.val = 0 ∨ q.val = 0 ∨ f.val < q.val) :
    Refuses m (m.fund b a eb ea f q inc) COLLATERAL_ALLOCATION_MISMATCH :=
  refusesBA (h.fund b a eb ea f q inc)
    (by rw [fund, ite_eq_right (not_ne_or h1 h2), ite_eq_left h3])

/-- A funding of a basis above the free atoms is refused with `InsufficientBalance`. -/
theorem fund_refused_balance (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    {inc : Bool} (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : FundAccepts (m.alloc a) inc) (h4 : f.val ≠ 0) (h5 : q.val ≠ 0) (h6 : q.val ≤ f.val)
    (h7 : (m.bucket b).free < f.val) :
    Refuses m (m.fund b a eb ea f q inc) INSUFFICIENT_BALANCE :=
  refusesBA (h.fund b a eb ea f q inc)
    (by rw [fund, ite_eq_right (not_ne_or h1 h2), ite_eq_right (not_shape h3 h4 h5 h6),
      ite_eq_left h7])

/-- A funding past `u64::MAX` (deployed basis, a revision, the allocation's basis or margin) is
    refused with `Overflow`. -/
theorem fund_refused_overflow (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    {inc : Bool} (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : FundAccepts (m.alloc a) inc) (h4 : f.val ≠ 0) (h5 : q.val ≠ 0) (h6 : q.val ≤ f.val)
    (h7 : f.val ≤ (m.bucket b).free)
    (h8 : U64_MAX < (m.bucket b).deployed + f.val ∨ U64_MAX < (m.bucket b).revision + 1 ∨
      U64_MAX < (if inc then (m.alloc a).funded else 0) + f.val ∨
      U64_MAX < (if inc then (m.alloc a).required else 0) + q.val ∨
      U64_MAX < (m.alloc a).revision + 1) :
    Refuses m (m.fund b a eb ea f q inc) OVERFLOW :=
  refusesBA (h.fund b a eb ea f q inc)
    (by rw [fund, ite_eq_right (not_ne_or h1 h2), ite_eq_right (not_shape h3 h4 h5 h6),
      ite_eq_right (Nat.not_lt.2 h7), ite_eq_left h8])

/-! ## Reserve an order -/

/-- What a reservation that returns accounts requires and writes: the expected revisions are the
    stored ones, the allocation is reusable, the basis and the margin are not 0, the margin is at
    most the basis and the basis at most the free atoms; the bucket moves the basis from its free
    atoms to its deployed basis with its revision up by 1; the allocation becomes `Reserved` with
    that basis and margin, nothing returnable and its revision up by 1. -/
theorem reserve_result (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea f q : Std.U64}
    (hx : m.reserve b a eb ea f q = ok (.Ok (cb, ca))) :
    (m.bucket b).revision = eb.val ∧ (m.alloc a).revision = ea.val ∧ Reusable (m.alloc a) ∧
      f.val ≠ 0 ∧ q.val ≠ 0 ∧ q.val ≤ f.val ∧ f.val ≤ (m.bucket b).free ∧
      m.bucket cb = { m.bucket b with
        free := (m.bucket b).free - f.val, deployed := (m.bucket b).deployed + f.val,
        revision := (m.bucket b).revision + 1 } ∧
      m.alloc ca = {
        status := .reserved, funded := f.val, required := q.val, returnable := 0,
        revision := (m.alloc a).revision + 1 } ∧
      m.keepB cb = m.keepB b ∧ m.keepA ca = m.keepA a := by
  have ha := h.reserve b a eb ea f q
  cases hs : reserve (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, rfl⟩ := reserve_ok hs
    rw [hs] at ha
    obtain ⟨cb', ca', hb1, hb2, ha1, ha2, hc⟩ := ha
    rw [hx] at hc
    obtain ⟨rfl, rfl⟩ := encBA_ok hc.symm
    exact ⟨h1, h2, h3, h4, h5, h6, h7, hb1, ha1, hb2, ha2⟩

/-- A reservation keeps the bucket's collateral and adds the basis to the deployed basis. -/
theorem reserve_conserves (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea f q : Std.U64}
    (hx : m.reserve b a eb ea f q = ok (.Ok (cb, ca))) :
    (m.bucket cb).free + (m.bucket cb).deployed = (m.bucket b).free + (m.bucket b).deployed ∧
      (m.bucket cb).deployed = (m.bucket b).deployed + f.val := by
  obtain ⟨-, -, -, -, -, -, h7, hb, -⟩ := reserve_result h hx
  rw [hb]; dsimp only; constructor <;> omega

/-- A reservation whose expected bucket or allocation revision is not the stored one is refused
    with `StateVersionMismatch`. -/
theorem reserve_refused_version (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (f q : Std.U64) (h1 : (m.bucket b).revision ≠ eb.val ∨ (m.alloc a).revision ≠ ea.val) :
    Refuses m (m.reserve b a eb ea f q) STATE_VERSION_MISMATCH :=
  refusesBA (h.reserve b a eb ea f q) (by rw [reserve, ite_eq_left h1])

/-- A reservation on an allocation that is not reusable, or of a basis or a margin of 0, or of a
    margin above the basis, is refused with `CollateralAllocationMismatch`. -/
theorem reserve_refused_shape (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : ¬ Reusable (m.alloc a) ∨ f.val = 0 ∨ q.val = 0 ∨ f.val < q.val) :
    Refuses m (m.reserve b a eb ea f q) COLLATERAL_ALLOCATION_MISMATCH :=
  refusesBA (h.reserve b a eb ea f q)
    (by rw [reserve, ite_eq_right (not_ne_or h1 h2), ite_eq_left h3])

/-- A reservation of a basis above the free atoms is refused with `InsufficientBalance`. -/
theorem reserve_refused_balance (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : Reusable (m.alloc a)) (h4 : f.val ≠ 0) (h5 : q.val ≠ 0) (h6 : q.val ≤ f.val)
    (h7 : (m.bucket b).free < f.val) :
    Refuses m (m.reserve b a eb ea f q) INSUFFICIENT_BALANCE :=
  refusesBA (h.reserve b a eb ea f q)
    (by rw [reserve, ite_eq_right (not_ne_or h1 h2), ite_eq_right (not_shape h3 h4 h5 h6),
      ite_eq_left h7])

/-- A reservation past `u64::MAX` (deployed basis or a revision) is refused with `Overflow`. -/
theorem reserve_refused_overflow (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : Reusable (m.alloc a)) (h4 : f.val ≠ 0) (h5 : q.val ≠ 0) (h6 : q.val ≤ f.val)
    (h7 : f.val ≤ (m.bucket b).free)
    (h8 : U64_MAX < (m.bucket b).deployed + f.val ∨ U64_MAX < (m.bucket b).revision + 1 ∨
      U64_MAX < (m.alloc a).revision + 1) :
    Refuses m (m.reserve b a eb ea f q) OVERFLOW :=
  refusesBA (h.reserve b a eb ea f q)
    (by rw [reserve, ite_eq_right (not_ne_or h1 h2), ite_eq_right (not_shape h3 h4 h5 h6),
      ite_eq_right (Nat.not_lt.2 h7), ite_eq_left h8])

/-! ## Cancel an order -/

/-- What a cancellation that returns accounts requires and writes: the expected revisions are the
    stored ones, the allocation is `Reserved` with a basis at most the deployed basis; the bucket
    moves that basis from its deployed basis back to its free atoms with its revision up by 1;
    the allocation becomes `Ready` with nothing funded, required or returnable and its revision
    up by 1. -/
theorem cancel_result (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea : Std.U64}
    (hx : m.cancel b a eb ea = ok (.Ok (cb, ca))) :
    (m.bucket b).revision = eb.val ∧ (m.alloc a).revision = ea.val ∧
      (m.alloc a).status = .reserved ∧ (m.alloc a).funded ≤ (m.bucket b).deployed ∧
      m.bucket cb = { m.bucket b with
        free := (m.bucket b).free + (m.alloc a).funded,
        deployed := (m.bucket b).deployed - (m.alloc a).funded,
        revision := (m.bucket b).revision + 1 } ∧
      m.alloc ca = {
        status := .ready, funded := 0, required := 0, returnable := 0,
        revision := (m.alloc a).revision + 1 } ∧
      m.keepB cb = m.keepB b ∧ m.keepA ca = m.keepA a := by
  have ha := h.cancel b a eb ea
  cases hs : cancel (m.bucket b) (m.alloc a) eb.val ea.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    obtain ⟨h1, h2, h3, -, h5, -, -, rfl⟩ := cancel_ok hs
    rw [hs] at ha
    obtain ⟨cb', ca', hb1, hb2, ha1, ha2, hc⟩ := ha
    rw [hx] at hc
    obtain ⟨rfl, rfl⟩ := encBA_ok hc.symm
    exact ⟨h1, h2, h3, h5, hb1, ha1, hb2, ha2⟩

/-- A cancellation keeps the bucket's collateral and takes the reserved basis out of the deployed
    basis. -/
theorem cancel_conserves (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea : Std.U64}
    (hx : m.cancel b a eb ea = ok (.Ok (cb, ca))) :
    (m.bucket cb).free + (m.bucket cb).deployed = (m.bucket b).free + (m.bucket b).deployed ∧
      (m.bucket cb).deployed + (m.alloc a).funded = (m.bucket b).deployed := by
  obtain ⟨-, -, -, h5, hb, -⟩ := cancel_result h hx
  rw [hb]; dsimp only; constructor <;> omega

/-- A cancellation whose expected bucket or allocation revision is not the stored one is refused
    with `StateVersionMismatch`. -/
theorem cancel_refused_version (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h1 : (m.bucket b).revision ≠ eb.val ∨ (m.alloc a).revision ≠ ea.val) :
    Refuses m (m.cancel b a eb ea) STATE_VERSION_MISMATCH :=
  refusesBA (h.cancel b a eb ea) (by rw [cancel, ite_eq_left h1])

/-- A cancellation of an allocation that is not `Reserved` is refused with
    `CollateralAllocationMismatch`. -/
theorem cancel_refused_status (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status ≠ .reserved) :
    Refuses m (m.cancel b a eb ea) COLLATERAL_ALLOCATION_MISMATCH :=
  refusesBA (h.cancel b a eb ea)
    (by rw [cancel, ite_eq_right (not_ne_or h1 h2), ite_eq_left h3])

/-- A cancellation that would take the free atoms past `u64::MAX` is refused with `Overflow`. -/
theorem cancel_refused_free_overflow (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status = .reserved)
    (h4 : U64_MAX < (m.bucket b).free + (m.alloc a).funded) :
    Refuses m (m.cancel b a eb ea) OVERFLOW :=
  refusesBA (h.cancel b a eb ea) (by
    rw [cancel, ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ (m.alloc a).status ≠ .reserved from fun hc => hc h3), ite_eq_left h4])

/-- A cancellation of a basis above the deployed basis is refused with
    `CollateralConservationViolation`. -/
theorem cancel_refused_conservation (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status = .reserved)
    (h4 : (m.bucket b).free + (m.alloc a).funded ≤ U64_MAX)
    (h5 : (m.bucket b).deployed < (m.alloc a).funded) :
    Refuses m (m.cancel b a eb ea) COLLATERAL_CONSERVATION_VIOLATION :=
  refusesBA (h.cancel b a eb ea) (by
    rw [cancel, ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ (m.alloc a).status ≠ .reserved from fun hc => hc h3),
      ite_eq_right (Nat.not_lt.2 h4), ite_eq_left h5])

/-- A cancellation that would take a revision past `u64::MAX` is refused with `Overflow`. -/
theorem cancel_refused_revision_overflow (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status = .reserved)
    (h4 : (m.bucket b).free + (m.alloc a).funded ≤ U64_MAX)
    (h5 : (m.alloc a).funded ≤ (m.bucket b).deployed)
    (h6 : U64_MAX < (m.bucket b).revision + 1 ∨ U64_MAX < (m.alloc a).revision + 1) :
    Refuses m (m.cancel b a eb ea) OVERFLOW :=
  refusesBA (h.cancel b a eb ea) (by
    rw [cancel, ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ (m.alloc a).status ≠ .reserved from fun hc => hc h3),
      ite_eq_right (Nat.not_lt.2 h4), ite_eq_right (Nat.not_lt.2 h5), ite_eq_left h6])

/-! ## Consume an order -/

/-- What a consumption that returns accounts requires and writes: the expected revisions are the
    stored ones, the allocation is `Reserved` with a basis at most the deployed basis, the new
    basis and margin are not 0 and the margin is at most the basis; the allocation becomes
    `consumed a f q`; the bucket is returned as it is when the new basis is the reserved one, and
    otherwise has the reserved basis back in its free atoms and the new basis (at most the free
    atoms plus the reserved basis) out of them, with its revision up by 1. -/
theorem consume_result (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea f q : Std.U64}
    (hx : m.consume b a eb ea f q = ok (.Ok (cb, ca))) :
    (m.bucket b).revision = eb.val ∧ (m.alloc a).revision = ea.val ∧
      (m.alloc a).status = .reserved ∧ f.val ≠ 0 ∧ q.val ≠ 0 ∧ q.val ≤ f.val ∧
      (m.alloc a).funded ≤ (m.bucket b).deployed ∧
      m.alloc ca = consumed (m.alloc a) f.val q.val ∧ m.keepA ca = m.keepA a ∧
      ((f.val = (m.alloc a).funded ∧ cb = b) ∨
        (f.val ≠ (m.alloc a).funded ∧ f.val ≤ (m.bucket b).free + (m.alloc a).funded ∧
          m.bucket cb = { m.bucket b with
            free := (m.bucket b).free + (m.alloc a).funded - f.val,
            deployed := (m.bucket b).deployed - (m.alloc a).funded + f.val,
            revision := (m.bucket b).revision + 1 } ∧ m.keepB cb = m.keepB b)) := by
  have ha := h.consume b a eb ea f q
  cases hs : consume (m.bucket b) (m.alloc a) eb.val ea.val f.val q.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, hst⟩ := consume_ok hs
    rcases hst with ⟨h8, rfl⟩ | ⟨h8, -, h9, -, -, rfl⟩
    · rw [hs] at ha
      obtain ⟨cb', ca', hb1, hb2, ha1, ha2, hc⟩ := ha
      rw [hx] at hc
      obtain ⟨rfl, rfl⟩ := encBA_ok hc.symm
      exact ⟨h1, h2, h3, h4, h5, h6, h7, ha1, ha2, .inl ⟨h8, h.bucket_ext _ _ hb1 hb2⟩⟩
    · rw [hs] at ha
      obtain ⟨cb', ca', hb1, hb2, ha1, ha2, hc⟩ := ha
      rw [hx] at hc
      obtain ⟨rfl, rfl⟩ := encBA_ok hc.symm
      exact ⟨h1, h2, h3, h4, h5, h6, h7, ha1, ha2, .inr ⟨h8, h9, hb1, hb2⟩⟩

/-- A consumption keeps the bucket's collateral (free plus deployed atoms). -/
theorem consume_conserves (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea f q : Std.U64}
    (hx : m.consume b a eb ea f q = ok (.Ok (cb, ca))) :
    (m.bucket cb).free + (m.bucket cb).deployed = (m.bucket b).free + (m.bucket b).deployed := by
  obtain ⟨-, -, -, -, -, -, h7, -, -, hcase⟩ := consume_result h hx
  rcases hcase with ⟨-, rfl⟩ | ⟨-, h9, hb, -⟩
  · rfl
  · rw [hb]; dsimp only; omega

/-- A consumption whose expected bucket or allocation revision is not the stored one is refused
    with `StateVersionMismatch`. -/
theorem consume_refused_version (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (f q : Std.U64) (h1 : (m.bucket b).revision ≠ eb.val ∨ (m.alloc a).revision ≠ ea.val) :
    Refuses m (m.consume b a eb ea f q) STATE_VERSION_MISMATCH :=
  refusesBA (h.consume b a eb ea f q) (by rw [consume, ite_eq_left h1])

/-- A consumption of an allocation that is not `Reserved`, or of a basis or a margin of 0, or of
    a margin above the basis, or of a reserved basis above the deployed basis, is refused with
    `CollateralAllocationMismatch`. -/
theorem consume_refused_shape (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status ≠ .reserved ∨ f.val = 0 ∨ q.val = 0 ∨ f.val < q.val ∨
      (m.bucket b).deployed < (m.alloc a).funded) :
    Refuses m (m.consume b a eb ea f q) COLLATERAL_ALLOCATION_MISMATCH :=
  refusesBA (h.consume b a eb ea f q)
    (by rw [consume, ite_eq_right (not_ne_or h1 h2), ite_eq_left h3])

/-- A consumption whose new basis is above the free atoms plus the reserved basis is refused with
    `InsufficientBalance`. -/
theorem consume_refused_balance (h : Refines m) (b : m.B) (a : m.A) {eb ea f q : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status = .reserved) (h4 : f.val ≠ 0) (h5 : q.val ≠ 0)
    (h6 : q.val ≤ f.val) (h7 : (m.alloc a).funded ≤ (m.bucket b).deployed)
    (h8 : f.val ≠ (m.alloc a).funded)
    (h9 : (m.bucket b).free + (m.alloc a).funded ≤ U64_MAX)
    (h10 : (m.bucket b).free + (m.alloc a).funded < f.val) :
    Refuses m (m.consume b a eb ea f q) INSUFFICIENT_BALANCE :=
  refusesBA (h.consume b a eb ea f q) (by
    rw [consume, ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ ((m.alloc a).status ≠ .reserved ∨ f.val = 0 ∨ q.val = 0 ∨
          f.val < q.val ∨ (m.bucket b).deployed < (m.alloc a).funded) from
        fun hc => hc.elim (· h3) fun hc => hc.elim h4 fun hc => hc.elim h5 fun hc =>
          hc.elim (Nat.not_lt.2 h6) (Nat.not_lt.2 h7)),
      ite_eq_right h8, ite_eq_right (Nat.not_lt.2 h9), ite_eq_left h10])

/-! ## Decrease the margin -/

/-- What a decrease that returns an allocation requires and writes: the expected revision is the
    stored one, the allocation is `Active`, the new margin is not 0 and at most the current one;
    the allocation holds the new margin and its revision up by 1, its other fields kept. -/
theorem decrease_result (h : Refines m) {a c : m.A} {er q : Std.U64}
    (hx : m.decrease a er q = ok (.Ok c)) :
    (m.alloc a).revision = er.val ∧ (m.alloc a).status = .active ∧ q.val ≠ 0 ∧
      q.val ≤ (m.alloc a).required ∧
      m.alloc c = { m.alloc a with required := q.val, revision := (m.alloc a).revision + 1 } ∧
      m.keepA c = m.keepA a := by
  have ha := h.decrease a er q
  cases hs : decrease (m.alloc a) er.val q.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    obtain ⟨h1, h2, h3, h4, -, rfl⟩ := decrease_ok hs
    rw [hs] at ha
    obtain ⟨c', hc1, hc2, hc3⟩ := ha
    rw [hx] at hc3
    obtain rfl := encA_ok hc3.symm
    exact ⟨h1, h2, h3, h4, hc1, hc2⟩

/-- A decrease whose expected revision is not the stored one is refused with
    `StateVersionMismatch`. -/
theorem decrease_refused_version (h : Refines m) (a : m.A) {er : Std.U64} (q : Std.U64)
    (h1 : (m.alloc a).revision ≠ er.val) :
    Refuses m (m.decrease a er q) STATE_VERSION_MISMATCH :=
  refusesA (h.decrease a er q) (by rw [decrease, ite_eq_left h1])

/-- A decrease of an allocation that is not `Active`, or to a margin of 0, or to a margin above
    the current one, is refused with `CollateralAllocationMismatch`. -/
theorem decrease_refused_shape (h : Refines m) (a : m.A) {er q : Std.U64}
    (h1 : (m.alloc a).revision = er.val)
    (h2 : (m.alloc a).status ≠ .active ∨ q.val = 0 ∨ (m.alloc a).required < q.val) :
    Refuses m (m.decrease a er q) COLLATERAL_ALLOCATION_MISMATCH :=
  refusesA (h.decrease a er q)
    (by rw [decrease, ite_eq_right (show ¬ (m.alloc a).revision ≠ er.val from fun hc => hc h1),
      ite_eq_left h2])

/-- A decrease that would take the revision past `u64::MAX` is refused with `Overflow`. -/
theorem decrease_refused_overflow (h : Refines m) (a : m.A) {er q : Std.U64}
    (h1 : (m.alloc a).revision = er.val) (h2 : (m.alloc a).status = .active)
    (h3 : q.val ≠ 0) (h4 : q.val ≤ (m.alloc a).required)
    (h5 : U64_MAX < (m.alloc a).revision + 1) :
    Refuses m (m.decrease a er q) OVERFLOW :=
  refusesA (h.decrease a er q)
    (by rw [decrease, ite_eq_right (show ¬ (m.alloc a).revision ≠ er.val from fun hc => hc h1),
      ite_eq_right (show ¬ ((m.alloc a).status ≠ .active ∨ q.val = 0 ∨
          (m.alloc a).required < q.val) from
        fun hc => hc.elim (· h2) fun hc => hc.elim h3 (Nat.not_lt.2 h4)),
      ite_eq_left h5])

/-! ## Pending return -/

/-- What a pending return that returns an allocation requires and writes: the expected revision
    is the stored one; and either the allocation was `Active` and is now `PendingReturn` with `r`
    returnable atoms and its revision up by 1, its other fields kept; or it was `PendingReturn`
    with `r` returnable atoms already, or `Swept` and asked for 0, and is returned as it is. -/
theorem pendingReturn_result (h : Refines m) {a c : m.A} {er r : Std.U64}
    (hx : m.pendingReturn a er r = ok (.Ok c)) :
    (m.alloc a).revision = er.val ∧
      (((m.alloc a).status = .active ∧
          m.alloc c = { m.alloc a with
            status := .pendingReturn, returnable := r.val,
            revision := (m.alloc a).revision + 1 } ∧ m.keepA c = m.keepA a) ∨
        ((m.alloc a).status = .pendingReturn ∧ (m.alloc a).returnable = r.val ∧ c = a) ∨
        ((m.alloc a).status = .swept ∧ r.val = 0 ∧ c = a)) := by
  have ha := h.pendingReturn a er r
  cases hs : pendingReturn (m.alloc a) er.val r.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    obtain ⟨h1, hcase⟩ := pendingReturn_ok hs
    refine ⟨h1, ?_⟩
    rcases hcase with ⟨h2, -, rfl⟩ | ⟨h2, h3, rfl⟩ | ⟨h2, h3, rfl⟩
    · rw [hs] at ha
      obtain ⟨c', hc1, hc2, hc3⟩ := ha
      rw [hx] at hc3
      obtain rfl := encA_ok hc3.symm
      exact .inl ⟨h2, hc1, hc2⟩
    · rw [hs] at ha
      have ha' : m.pendingReturn a er r = ok (.Ok a) := ha
      rw [hx] at ha'
      have hq := Result.ok_injective ha'
      injection hq with hq
      subst hq
      exact .inr (.inl ⟨h2, h3, rfl⟩)
    · rw [hs] at ha
      have ha' : m.pendingReturn a er r = ok (.Ok a) := ha
      rw [hx] at ha'
      have hq := Result.ok_injective ha'
      injection hq with hq
      subst hq
      exact .inr (.inr ⟨h2, h3, rfl⟩)

/-- A pending return whose expected revision is not the stored one is refused with
    `StateVersionMismatch`. -/
theorem pendingReturn_refused_version (h : Refines m) (a : m.A) {er : Std.U64} (r : Std.U64)
    (h1 : (m.alloc a).revision ≠ er.val) :
    Refuses m (m.pendingReturn a er r) STATE_VERSION_MISMATCH :=
  refusesA (h.pendingReturn a er r) (by rw [pendingReturn, ite_eq_left h1])

/-- A pending return on a `Ready` or `Reserved` allocation, on a `PendingReturn` allocation with
    other returnable atoms, or on a `Swept` allocation for more than 0, is refused with
    `OperationSequenceMismatch`. -/
theorem pendingReturn_refused_sequence (h : Refines m) (a : m.A) {er r : Std.U64}
    (h1 : (m.alloc a).revision = er.val)
    (h2 : (m.alloc a).status = .ready ∨ (m.alloc a).status = .reserved ∨
      ((m.alloc a).status = .pendingReturn ∧ (m.alloc a).returnable ≠ r.val) ∨
      ((m.alloc a).status = .swept ∧ r.val ≠ 0)) :
    Refuses m (m.pendingReturn a er r) OPERATION_SEQUENCE_MISMATCH := by
  refine refusesA (h.pendingReturn a er r) ?_
  rw [pendingReturn, ite_eq_right (show ¬ (m.alloc a).revision ≠ er.val from fun hc => hc h1)]
  rcases h2 with hs | hs | ⟨hs, hr⟩ | ⟨hs, hr⟩
  · rw [hs]
  · rw [hs]
  · rw [hs]; exact ite_eq_right hr
  · rw [hs]; exact ite_eq_right hr

/-- A pending return of an `Active` allocation whose revision is `u64::MAX` is refused with
    `Overflow`. -/
theorem pendingReturn_refused_overflow (h : Refines m) (a : m.A) {er r : Std.U64}
    (h1 : (m.alloc a).revision = er.val) (h2 : (m.alloc a).status = .active)
    (h3 : U64_MAX < (m.alloc a).revision + 1) :
    Refuses m (m.pendingReturn a er r) OVERFLOW := by
  refine refusesA (h.pendingReturn a er r) ?_
  rw [pendingReturn, ite_eq_right (show ¬ (m.alloc a).revision ≠ er.val from fun hc => hc h1),
    h2]
  exact ite_eq_left h3

/-! ## Sweep -/

/-- A sweep of a `Swept` allocation returns the bucket and the allocation as they are, whatever
    the expected revisions. -/
theorem sweep_swept (h : Refines m) (b : m.B) (a : m.A) (eb ea : Std.U64)
    (hs : (m.alloc a).status = .swept) : m.sweep b a eb ea = ok (.Ok (b, a)) := by
  have ha := h.sweep b a eb ea
  rw [sweep, ite_eq_left hs] at ha
  exact ha

/-- What a sweep that returns accounts requires and writes: the allocation was `Swept` and both
    are returned as they are; or it was `PendingReturn`, the expected revisions are the stored
    ones and its basis is at most the deployed basis, the bucket takes the basis out of its
    deployed basis and adds the returnable atoms to its free atoms with its revision up by 1, and
    the allocation becomes `Swept` with nothing funded, required or returnable and its revision
    up by 1. -/
theorem sweep_result (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea : Std.U64}
    (hx : m.sweep b a eb ea = ok (.Ok (cb, ca))) :
    ((m.alloc a).status = .swept ∧ cb = b ∧ ca = a) ∨
      ((m.alloc a).status = .pendingReturn ∧ (m.bucket b).revision = eb.val ∧
        (m.alloc a).revision = ea.val ∧ (m.alloc a).funded ≤ (m.bucket b).deployed ∧
        m.bucket cb = { m.bucket b with
          deployed := (m.bucket b).deployed - (m.alloc a).funded,
          free := (m.bucket b).free + (m.alloc a).returnable,
          revision := (m.bucket b).revision + 1 } ∧
        m.alloc ca = {
          status := .swept, funded := 0, required := 0, returnable := 0,
          revision := (m.alloc a).revision + 1 } ∧
        m.keepB cb = m.keepB b ∧ m.keepA ca = m.keepA a) := by
  have ha := h.sweep b a eb ea
  cases hs : sweep (m.bucket b) (m.alloc a) eb.val ea.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hx] at he; cases Result.ok_injective he
  | ok st =>
    rcases sweep_ok hs with ⟨h0, rfl⟩ | ⟨h0, h1, h2, h3, -, -, -, rfl⟩
    · rw [hs] at ha
      have ha' : m.sweep b a eb ea = ok (.Ok (b, a)) := ha
      rw [hx] at ha'
      have hq := Result.ok_injective ha'
      injection hq with hq
      injection hq with e1 e2
      exact .inl ⟨h0, e1, e2⟩
    · rw [hs] at ha
      obtain ⟨cb', ca', hb1, hb2, ha1, ha2, hc⟩ := ha
      rw [hx] at hc
      obtain ⟨rfl, rfl⟩ := encBA_ok hc.symm
      exact .inr ⟨h0, h1, h2, h3, hb1, ha1, hb2, ha2⟩

/-- A sweep either changes nothing, or takes the allocation's basis out of the bucket's deployed
    basis and adds its returnable atoms to the free atoms: the bucket's collateral plus the basis
    after is its collateral plus the returnable atoms before. -/
theorem sweep_moves (h : Refines m) {b cb : m.B} {a ca : m.A} {eb ea : Std.U64}
    (hx : m.sweep b a eb ea = ok (.Ok (cb, ca))) :
    (cb = b ∧ ca = a) ∨
      (m.bucket cb).free + (m.bucket cb).deployed + (m.alloc a).funded =
        (m.bucket b).free + (m.bucket b).deployed + (m.alloc a).returnable := by
  rcases sweep_result h hx with ⟨-, h1, h2⟩ | ⟨-, -, -, h3, hb, -⟩
  · exact .inl ⟨h1, h2⟩
  · right; rw [hb]; dsimp only; omega

/-- A sweep of a `PendingReturn` allocation whose expected revisions are the stored ones, whose
    basis is at most the deployed basis, and with no sum past `u64::MAX`, returns the encodings of
    the bucket and the allocation that `sweep_result` describes. -/
theorem sweep_accepts (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h0 : (m.alloc a).status = .pendingReturn) (h1 : (m.bucket b).revision = eb.val)
    (h2 : (m.alloc a).revision = ea.val) (h3 : (m.alloc a).funded ≤ (m.bucket b).deployed)
    (h4 : (m.bucket b).free + (m.alloc a).returnable ≤ U64_MAX)
    (h5 : (m.bucket b).revision + 1 ≤ U64_MAX) (h6 : (m.alloc a).revision + 1 ≤ U64_MAX) :
    ∃ cb ca, m.bucket cb = { m.bucket b with
        deployed := (m.bucket b).deployed - (m.alloc a).funded,
        free := (m.bucket b).free + (m.alloc a).returnable,
        revision := (m.bucket b).revision + 1 } ∧ m.keepB cb = m.keepB b ∧
      m.alloc ca = {
        status := .swept, funded := 0, required := 0, returnable := 0,
        revision := (m.alloc a).revision + 1 } ∧ m.keepA ca = m.keepA a ∧
      m.sweep b a eb ea = m.encBA cb ca := by
  have ha := h.sweep b a eb ea
  rw [sweep_write h0 h1 h2 h3 h4 h5 h6] at ha
  exact ha

/-- A sweep of an allocation that is not `Swept`, whose expected bucket or allocation revision is
    not the stored one, is refused with `StateVersionMismatch`. -/
theorem sweep_refused_version (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h0 : (m.alloc a).status ≠ .swept)
    (h1 : (m.bucket b).revision ≠ eb.val ∨ (m.alloc a).revision ≠ ea.val) :
    Refuses m (m.sweep b a eb ea) STATE_VERSION_MISMATCH :=
  refusesBA (h.sweep b a eb ea) (by rw [sweep, ite_eq_right h0, ite_eq_left h1])

/-- A sweep of an allocation that is neither `Swept` nor `PendingReturn` is refused with
    `OperationSequenceMismatch`. -/
theorem sweep_refused_sequence (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h0 : (m.alloc a).status ≠ .swept) (h1 : (m.bucket b).revision = eb.val)
    (h2 : (m.alloc a).revision = ea.val) (h3 : (m.alloc a).status ≠ .pendingReturn) :
    Refuses m (m.sweep b a eb ea) OPERATION_SEQUENCE_MISMATCH :=
  refusesBA (h.sweep b a eb ea)
    (by rw [sweep, ite_eq_right h0, ite_eq_right (not_ne_or h1 h2), ite_eq_left h3])

/-- A sweep of a basis above the deployed basis is refused with
    `CollateralConservationViolation`. -/
theorem sweep_refused_conservation (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status = .pendingReturn)
    (h4 : (m.bucket b).deployed < (m.alloc a).funded) :
    Refuses m (m.sweep b a eb ea) COLLATERAL_CONSERVATION_VIOLATION :=
  refusesBA (h.sweep b a eb ea) (by
    rw [sweep, ite_eq_right (show ¬ (m.alloc a).status = .swept by
        rw [h3]; exact fun hc => Status.noConfusion hc),
      ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ (m.alloc a).status ≠ .pendingReturn from fun hc => hc h3),
      ite_eq_left h4])

/-- A sweep past `u64::MAX` (free atoms or a revision) is refused with `Overflow`. -/
theorem sweep_refused_overflow (h : Refines m) (b : m.B) (a : m.A) {eb ea : Std.U64}
    (h1 : (m.bucket b).revision = eb.val) (h2 : (m.alloc a).revision = ea.val)
    (h3 : (m.alloc a).status = .pendingReturn)
    (h4 : (m.alloc a).funded ≤ (m.bucket b).deployed)
    (h5 : U64_MAX < (m.bucket b).free + (m.alloc a).returnable ∨
      U64_MAX < (m.bucket b).revision + 1 ∨ U64_MAX < (m.alloc a).revision + 1) :
    Refuses m (m.sweep b a eb ea) OVERFLOW :=
  refusesBA (h.sweep b a eb ea) (by
    rw [sweep, ite_eq_right (show ¬ (m.alloc a).status = .swept by
        rw [h3]; exact fun hc => Status.noConfusion hc),
      ite_eq_right (not_ne_or h1 h2),
      ite_eq_right (show ¬ (m.alloc a).status ≠ .pendingReturn from fun hc => hc h3),
      ite_eq_right (Nat.not_lt.2 h4), ite_eq_left h5])

end Headline.CrossM
