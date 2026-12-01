/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Session
public import Props.SessionOrder

/-!
# Headline theorems on the extracted session checks

Headline theorems on the extracted session checks, from `Interface.Session` and the properties
in `Spec/SessionM.lean`, `Spec/SessionOrder.lean` and `Props/SessionOrder.lean`.

Rust source: `session.rs` under `programs/engine/src` at commit 8f7606dd, as `Interface.Session`
gives it.

The theorems take the `Refines` statements of `Interface.Session` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Session
open Interface.Session RealSpec.SessionM RealSpec.SessionOrder

variable {m : Model}

/-- A check read as "accept when `P`, else the error `c`" never fails, returns `Ok` exactly when
    `P` holds, and any error it returns reads as `c`. -/
theorem accepts {E : Type} {code : E → Nat} {x : Result (core.result.Result Unit E)} {P : Prop}
    [Decidable P] {c : Nat}
    (hx : Interface.Refines code x (fun _ => ()) (if P then .ok () else .error c)) :
    ∃ r, x = ok r ∧ (r = .Ok () ↔ P) ∧ ∀ e, r = .Err e → code e = c := by
  obtain ⟨r, hr, hs⟩ := hx
  refine ⟨r, hr, ?_⟩
  cases r with
  | Ok u =>
    cases u
    by_cases hP : P
    · exact ⟨iff_of_true rfl hP, fun e he => by cases he⟩
    · rw [ite_eq_right hP] at hs; exact absurd hs (by simp [Interface.readR])
  | Err e =>
    by_cases hP : P
    · rw [ite_eq_left hP] at hs; exact absurd hs (by simp [Interface.readR])
    · rw [ite_eq_right hP] at hs
      refine ⟨iff_of_false (fun h => by cases h) hP, fun e' he => ?_⟩
      cases he
      exact Except.error.inj hs

/-- The confidence, when returned, is at most 10,000 basis points. -/
theorem confidence_le_10000 (h : Refines m) {metrics : Array Std.I64 8#usize} {v : Std.U16}
    (hr : m.legit_confidence_bps metrics = ok (.Ok v)) : v.val ≤ 10000 := by
  have hs := (h.legit_confidence_bps metrics).ok_spec hr
  revert hs
  split
  · intro hs; have := Except.ok.inj hs; omega
  · split
    · intro hs; cases hs
    · intro hs; rw [← Except.ok.inj hs]; exact confidence_le _ _

/-- The legitimacy score, when returned, is at most 10,000 basis points. -/
theorem score_le_10000 (h : Refines m) {metrics : Array Std.I64 8#usize} {v : Std.U16}
    (hr : m.legit_score_bps metrics = ok (.Ok v)) : v.val ≤ 10000 := by
  have hs := (h.legit_score_bps metrics).ok_spec hr
  revert hs
  split
  · intro hs; have := Except.ok.inj hs; omega
  · split
    · intro hs; cases hs
    · split
      · intro hs; have := Except.ok.inj hs; omega
      · split
        · intro hs; cases hs
        · intro hs; rw [← Except.ok.inj hs]; exact score_le _ _ _ _ _ _

/-- Under review (bit 1 of the eighth metric), both the confidence and the score are 0. -/
theorem scores_zero_under_review (h : Refines m) (metrics : Array Std.I64 8#usize)
    (hu : underReview (metrics.val[7]!).bv.toNat = true) :
    (∃ v, m.legit_confidence_bps metrics = ok (.Ok v) ∧ v.val = 0) ∧
      ∃ v, m.legit_score_bps metrics = ok (.Ok v) ∧ v.val = 0 :=
  ⟨(h.legit_confidence_bps metrics).spec_ok (w := 0) (by rw [ite_eq_left hu]),
    (h.legit_score_bps metrics).spec_ok (w := 0) (by rw [ite_eq_left hu])⟩

/-- `validate_long_lived_limits` never fails; it accepts exactly the limits of `limitsOk` and
    refuses any other with `TradingSessionScopeExceeded`. -/
theorem long_lived_limits_exact (h : Refines m) (scope : Std.U64) (lev : Std.U32)
    (orders : Std.U16) (posN cumN loss window : Std.U64) (actions : Std.U16) :
    ∃ r, m.validate_long_lived_limits scope lev orders posN cumN loss window actions = ok r ∧
      (r = .Ok () ↔ limitsOk scope.val lev.val orders.val posN.val cumN.val loss.val window.val
        actions.val) ∧ ∀ e, r = .Err e → m.code e = SCOPE_EXCEEDED :=
  accepts (h.validate_long_lived_limits scope lev orders posN cumN loss window actions)

/-- Accepted long-lived limits have at most 8 open orders, a position notional of at most 25,000
    and a cumulative notional of at most 250,000 (quote e6), a loss budget of at most 2,500, and
    at most 120 actions per window of at least 100 slots. -/
theorem long_lived_accepted_bounds (h : Refines m) {scope : Std.U64} {lev : Std.U32}
    {orders : Std.U16} {posN cumN loss window : Std.U64} {actions : Std.U16}
    (hr : m.validate_long_lived_limits scope lev orders posN cumN loss window actions =
      ok (.Ok ())) :
    orders.val ≤ 8 ∧ posN.val ≤ 25000000000 ∧ cumN.val ≤ 250000000000 ∧
      loss.val ≤ 2500000000 ∧ actions.val ≤ 120 ∧ 100 ≤ window.val := by
  obtain ⟨r, hr', hiff, -⟩ := long_lived_limits_exact h scope lev orders posN cumN loss window
    actions
  rw [hr] at hr'
  have hl := hiff.mp (Result.ok_injective hr').symm
  exact ⟨hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩

/-- `add_u128` never wraps: the 16-byte counter (little-endian) either reads exactly the old
    value plus the delta, with `Ok`, or is left unchanged, with `Overflow`. -/
theorem add_u128_no_wrap (h : Refines m) (t : Array Std.U8 16#usize) (d : Std.U128) :
    ∃ r t', m.add_u128 t d = ok (r, t') ∧
      ((r = .Ok () ∧
          (core.num.U128.from_le_bytes t').val = (core.num.U128.from_le_bytes t).val + d.val) ∨
        ((∃ e, r = .Err e ∧ m.code e = OVERFLOW) ∧ t' = t)) := by
  obtain ⟨r, t', hx, hs⟩ := h.add_u128 t d
  refine ⟨r, t', hx, ?_⟩
  split at hs
  · exact .inl hs
  · exact .inr hs

theorem bytes_length (a : Array Std.U8 32#usize) : (bytes a).length = 32 := by
  simp [bytes]

section Lanes
variable {lanes : Array (Array Std.U8 32#usize) 4#usize} {c : Nat}

theorem laneCond_of (hl : lanesFrom lanes c 0 = true) {i : Nat} (h4 : i < 4) :
    laneCond lanes c i = true :=
  List.all_eq_true.mp hl i (by simp; omega)

theorem lane_step (hl : lanesFrom lanes c 0 = true) {i : Nat} (h0 : 0 < i) (hc : i < c)
    (h4 : i < 4) : lexLt false (bytes (lane lanes (i - 1))) (bytes (lane lanes i)) = true := by
  have hall := laneCond_of hl h4
  unfold laneCond at hall
  rw [ite_eq_left hc] at hall
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall.2 with h | h
  · omega
  · exact h

theorem lane_lt (hl : lanesFrom lanes c 0 = true) {i j : Nat} (hij : i < j) (hc : j < c)
    (h4 : j < 4) : lexLt false (bytes (lane lanes i)) (bytes (lane lanes j)) = true := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hs := lane_step hl (i := k + 1) (by omega) hc h4
    rw [Nat.add_sub_cancel] at hs
    by_cases hk : i = k
    · subst hk; exact hs
    · exact lexLt_trans _ _ _ (ih (by omega) (by omega) (by omega)) hs

end Lanes

/-- An accepted lane list holds its first `lane_count` lanes (at most 4) non-zero and in strictly
    increasing byte order (`pubkey_bytes_lt`), so no lane twice, and zero keys after them. -/
theorem lanes_accepted (h : Refines m) {lanes : Array (Array Std.U8 32#usize) 4#usize}
    {c : Std.U16} (hr : m.validate_lane_address_order lanes c = ok (.Ok ())) :
    (∀ i j, i < j → j < c.val → j < 4 →
      lexLt false (bytes (lane lanes i)) (bytes (lane lanes j)) = true ∧
        lane lanes i ≠ lane lanes j) ∧
      (∀ i, i < c.val → i < 4 → (lane lanes i).val ≠ List.replicate 32 0#u8) ∧
      ∀ i, c.val ≤ i → i < 4 → (lane lanes i).val = List.replicate 32 0#u8 := by
  have hs := (h.validate_lane_address_order lanes c).ok_spec hr
  have hl : lanesFrom lanes c.val 0 = true := by
    by_cases hl : lanesFrom lanes c.val 0 = true
    · exact hl
    · rw [ite_eq_right hl] at hs; cases hs
  refine ⟨fun i j hij hc h4 => ?_, fun i hc h4 => ?_, fun i hc h4 => ?_⟩
  · have hlt := lane_lt hl hij hc h4
    refine ⟨hlt, fun he => ?_⟩
    rw [he, lexLt_self] at hlt
    cases hlt
  · have hall := laneCond_of hl h4
    unfold laneCond at hall
    rw [ite_eq_left hc] at hall
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hall
    exact hall.1
  · have hall := laneCond_of hl h4
    unfold laneCond at hall
    rw [ite_eq_right (by omega)] at hall
    exact of_decide_eq_true hall

section Markets
variable {ms : Array (Array Std.U8 32#usize) 4#usize} {incs : Array Std.U64 4#usize} {c : Nat}

theorem marketCond_of (hl : marketsFrom ms incs c 0 = true) {i : Nat} (h4 : i < 4) :
    marketCond ms incs c i = true :=
  List.all_eq_true.mp hl i (by simp; omega)

theorem market_step (hl : marketsFrom ms incs c 0 = true) {i : Nat} (h0 : 0 < i) (hc : i < c)
    (h4 : i < 4) :
    lexLt (decide ((inc incs (i - 1)).val < (inc incs i).val)) (bytes (market ms (i - 1)))
      (bytes (market ms i)) = true := by
  have hall := marketCond_of hl h4
  unfold marketCond at hall
  rw [ite_eq_left hc] at hall
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
  rcases hall.2 with h | h
  · omega
  · exact h

theorem market_lt (hl : marketsFrom ms incs c 0 = true) {i j : Nat} (hij : i < j) (hc : j < c)
    (h4 : j < 4) :
    lexLt (decide ((inc incs i).val < (inc incs j).val)) (bytes (market ms i))
      (bytes (market ms j)) = true := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hs := market_step hl (i := k + 1) (by omega) hc h4
    rw [Nat.add_sub_cancel] at hs
    by_cases hk : i = k
    · subst hk; exact hs
    · exact tuple_trans (by rw [bytes_length, bytes_length]) (by rw [bytes_length, bytes_length])
        (ih (by omega) (by omega) (by omega)) hs

end Markets

/-- An accepted market scope has a count of 1 to 4, its first `market_count` markets non-zero and
    in strictly increasing (market bytes, incarnation) order (`market_tuple_lt`), so no pair
    twice, and zero markets with incarnation 0 after them. -/
theorem market_scope_accepted (h : Refines m) {ms : Array (Array Std.U8 32#usize) 4#usize}
    {incs : Array Std.U64 4#usize} {c : Std.U16}
    (hr : m.validate_market_scope_entries ms incs c = ok (.Ok ())) :
    0 < c.val ∧ c.val ≤ 4 ∧
      (∀ i j, i < j → j < c.val →
        lexLt (decide ((inc incs i).val < (inc incs j).val)) (bytes (market ms i))
          (bytes (market ms j)) = true ∧ (market ms i, inc incs i) ≠ (market ms j, inc incs j)) ∧
      (∀ i, i < c.val → (market ms i).val ≠ List.replicate 32 0#u8) ∧
      ∀ i, c.val ≤ i → i < 4 → (market ms i).val = List.replicate 32 0#u8 ∧ inc incs i = 0#u64 := by
  have hs := (h.validate_market_scope_entries ms incs c).ok_spec hr
  have hp : 0 < c.val ∧ c.val ≤ 4 ∧ marketsFrom ms incs c.val 0 = true := by
    by_cases hp : 0 < c.val ∧ c.val ≤ 4 ∧ marketsFrom ms incs c.val 0 = true
    · exact hp
    · rw [ite_eq_right hp] at hs; cases hs
  obtain ⟨h0, h4, hl⟩ := hp
  refine ⟨h0, h4, fun i j hij hc => ?_, fun i hc => ?_, fun i hc hi4 => ?_⟩
  · have hlt := market_lt hl hij hc (by omega)
    refine ⟨hlt, fun he => ?_⟩
    simp only [Prod.mk.injEq] at he
    rw [he.1, he.2, tuple_irrefl] at hlt
    cases hlt
  · have hall := marketCond_of hl (i := i) (by omega)
    unfold marketCond at hall
    rw [ite_eq_left hc] at hall
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hall
    exact hall.1
  · have hall := marketCond_of hl hi4
    unfold marketCond at hall
    rw [ite_eq_right (by omega)] at hall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    exact hall

end Headline.Session
