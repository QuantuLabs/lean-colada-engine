/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.AccountingMod
public import Props.ConvertWide

/-!
# Headline theorems on the extracted functions of `accounting/mod.rs`

Headline theorems on the extracted functions of `accounting/mod.rs`, from
`Interface.AccountingMod` and the specification of `Spec/AccountingMod.lean`: a liquidation is
admitted exactly under the maintenance rule (the equity, the collateral value at the low price
rounded down plus the owner delta, at most the requirement, the maintenance rate of the notional
rounded up), each refusal with its condition, and the rule never protects a weaker position;
the binding check accepts exactly the margin of the given market, incarnation, collateral
descriptor and descriptor hash; the store writes the six live liability fields and no other
field; each error constructor gives its code; the vault ledger check accepts exactly when the
vault covers the recognized atoms and the ledger adds up, each refusal with its condition.

The theorems take the `Refines` statements of `Interface.AccountingMod` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace Headline.AccountingMod
open Interface.AccountingMod RealSpec.AccountingMod ColadaEngineM

variable {m : Model}

/-! ### The error constructors -/

/-- Each error constructor returns its error: `profile_error` `CollateralProfileMismatch` (73),
    `ledger_error` `CollateralLedgerMismatch` (74), `sequence_error` `OperationSequenceMismatch`
    (75), `allocation_error` `CollateralAllocationMismatch` (76), `conservation_error`
    `CollateralConservationViolation` (77), `overflow_error` `Overflow` (12), `underflow_error`
    `Underflow` (13) and `coverage_refused` `CoverageRefused` (126). -/
theorem error_codes (hm : Refines m) :
    Code m.code m.profile_error 73 ∧ Code m.code m.ledger_error 74 ∧
      Code m.code m.sequence_error 75 ∧ Code m.code m.allocation_error 76 ∧
      Code m.code m.conservation_error 77 ∧ Code m.code m.overflow_error 12 ∧
      Code m.code m.underflow_error 13 ∧ Code m.code m.coverage_refused 126 :=
  ⟨hm.profile_error, hm.ledger_error, hm.sequence_error, hm.allocation_error,
    hm.conservation_error, hm.overflow_error, hm.underflow_error, hm.coverage_refused⟩

/-! ### `require_same_binding` -/

/-- The binding check accepts exactly the margin that names the given market, market incarnation,
    collateral descriptor and descriptor hash. -/
theorem binding_ok_iff (hm : Refines m) (g : m.G) (mk : Array Std.U8 32#usize) (inc : Std.U64)
    (d h : Array Std.U8 32#usize) :
    m.require_same_binding g mk inc d h = ok (.Ok ()) ↔
      (m.market g = mk ∧ m.incarnation g = inc ∧ m.descriptor g = d ∧ m.hash g = h) := by
  have hb := hm.binding g mk inc d h
  constructor
  · intro hx
    have hs := hb.ok_spec hx
    exact of_decide_eq_true ((RealSpec.AccountingMod.binding_ok_iff _).1 hs)
  · intro hc
    have hs : binding (decide (m.market g = mk ∧ m.incarnation g = inc ∧ m.descriptor g = d ∧
        m.hash g = h)) = .ok () := by
      rw [decide_eq_true hc]; rfl
    obtain ⟨v, hv, -⟩ := hb.spec_ok hs
    cases v
    exact hv

/-- Any other margin is refused with `CollateralProfileMismatch` (73). -/
theorem binding_refused (hm : Refines m) {g : m.G} {mk : Array Std.U8 32#usize} {inc : Std.U64}
    {d h : Array Std.U8 32#usize}
    (hc : ¬ (m.market g = mk ∧ m.incarnation g = inc ∧ m.descriptor g = d ∧ m.hash g = h)) :
    ∃ e, m.require_same_binding g mk inc d h = ok (.Err e) ∧ m.code e = 73 := by
  have hs : binding (decide (m.market g = mk ∧ m.incarnation g = inc ∧ m.descriptor g = d ∧
      m.hash g = h)) = .error PROFILE := by
    rw [decide_eq_false hc]; rfl
  exact (hm.binding g mk inc d h).spec_err hs

/-! ### `LiveLiabilityCandidate::store` -/

/-- The store writes the candidate into the solvency account: the account it returns has the
    candidate's six live liability fields (floor base, entry notional, funding product, obligation
    count, open positive liability upper bound, side aggregates), and every other field of the
    account given. -/
theorem store_writes (hm : Refines m) (l : m.L) (s : m.S) :
    ∃ s', m.store l s = ok s' ∧ m.liab s' = m.liabOf l ∧ m.idS s' = m.idS s :=
  hm.store l s

/-- Storing the same candidate again changes nothing. -/
theorem store_again (hm : Refines m) {l : m.L} {s s' : m.S} (h : m.store l s = ok s') :
    m.store l s' = ok s' := by
  obtain ⟨s1, h1, l1, i1⟩ := hm.store l s
  rw [h] at h1
  have e1 := Result.ok_injective h1
  subst e1
  obtain ⟨s2, h2, l2, i2⟩ := hm.store l s'
  have e2 : s2 = s' := hm.solvency_ext s2 s' (by rw [i2]) (by rw [l2, l1])
  rw [h2, e2]

/-! ### `validate_maintenance_liquidation_vnext` -/

/-- A liquidation is admitted exactly under the maintenance rule: the function answers `Ok`
    exactly when the decimals have a scale `s` (6 to 9 decimals), the low price is not 0, the
    collateral value `⌊atoms · pLo · 10^6 / (s · 2^64)⌋` fits in `u64`, the equity (that value plus
    the owner delta) fits in `i128`, the requirement `⌈notional · bps / 10000⌉` fits in `u64`, and
    the equity is at most the requirement. -/
theorem maintenance_admitted (hm : Refines m) (atoms : Std.U64) (delta : Std.I128)
    (notional : Std.U64) (bps : Std.U16) (pLo : Std.U128) (d : Std.U8) :
    (∃ v, m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Ok v)) ↔
      ∃ s, collateralScale d.val = .ok s ∧ pLo.val ≠ 0 ∧
        collateralValue atoms.val pLo.val s ≤ U64_MAX ∧
        (collateralValue atoms.val pLo.val s : Int) + delta.val ≤ I128_MAX ∧
        requirement notional.val bps.val ≤ U64_MAX ∧
        (collateralValue atoms.val pLo.val s : Int) + delta.val ≤
          (requirement notional.val bps.val : Int) := by
  have hr := hm.maintenance atoms delta notional bps pLo d
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨s, h0, h1, h2, h3, h4, h5, -, -⟩ := maintenance_ok (hr.ok_spec hv)
    exact ⟨s, h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨s, h0, h1, h2, h3, h4, h5⟩
    obtain ⟨v, hv, -⟩ := hr.spec_ok (maintenance_of h0 h1 h2 h3 h4 h5)
    exact ⟨v, hv⟩

/-- What an admitted liquidation answers: the equity, the collateral value of the allocated atoms
    at the low price rounded down (the largest `q` with `q · s · 2^64 ≤ atoms · pLo · 10^6`) plus
    the owner delta; and the requirement, the maintenance rate of the notional rounded up (the least
    `r` with `notional · bps ≤ r · 10000`); the equity is at most the requirement. -/
theorem maintenance_answer (hm : Refines m) {atoms : Std.U64} {delta : Std.I128}
    {notional : Std.U64} {bps : Std.U16} {pLo : Std.U128} {d : Std.U8} {v : Std.I128 × Std.U64}
    (hv : m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Ok v)) :
    ∃ s, collateralScale d.val = .ok s ∧
      v.1.val = (collateralValue atoms.val pLo.val s : Int) + delta.val ∧
      v.2.val = requirement notional.val bps.val ∧ v.1.val ≤ (v.2.val : Int) ∧
      collateralValue atoms.val pLo.val s * (s * Q64) ≤ atoms.val * pLo.val * E6 ∧
      atoms.val * pLo.val * E6 < (collateralValue atoms.val pLo.val s + 1) * (s * Q64) ∧
      notional.val * bps.val ≤ v.2.val * 10000 ∧
      (v.2.val = 0 ∨ (v.2.val - 1) * 10000 < notional.val * bps.val) := by
  have hs := (hm.maintenance atoms delta notional bps pLo d).ok_spec hv
  obtain ⟨s, h0, -, -, -, -, h5, e1, e2⟩ := maintenance_ok hs
  have hpos := (RealSpec.ConvertWide.scale_bounds h0).1
  obtain ⟨c1, c2⟩ := collateralValue_spec (atoms := atoms.val) (pLo := pLo.val) hpos
  obtain ⟨r1, r2⟩ := requirement_spec notional.val bps.val
  refine ⟨s, h0, e1, e2, ?_, c1, c2, ?_, ?_⟩
  · rw [e1, e2]; exact h5
  · rw [e2]; exact r1
  · rw [e2]; exact r2

/-- Outside 6 to 9 decimals the liquidation is refused with `InvalidCollateralProfile` (72). -/
theorem maintenance_invalid_decimals (hm : Refines m) {atoms : Std.U64} {delta : Std.I128}
    {notional : Std.U64} {bps : Std.U16} {pLo : Std.U128} {d : Std.U8}
    (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Err e) ∧
      m.code e = 72 := by
  rcases RealSpec.ConvertWide.scale_cases d.val with ⟨hs, -⟩ | ⟨s, -, h6, h9⟩
  · exact (hm.maintenance atoms delta notional bps pLo d).spec_err (maintenance_decimals hs)
  · omega

/-- With 6 to 9 decimals and a zero low price, the liquidation is refused with
    `InvalidOraclePrice` (29). -/
theorem maintenance_zero_price (hm : Refines m) {atoms : Std.U64} {delta : Std.I128}
    {notional : Std.U64} {bps : Std.U16} {pLo : Std.U128} {d : Std.U8}
    (hd : 6 ≤ d.val ∧ d.val ≤ 9) (hp : pLo.val = 0) :
    ∃ e, m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Err e) ∧
      m.code e = 29 := by
  rcases RealSpec.ConvertWide.scale_cases d.val with ⟨-, h⟩ | ⟨s, hs, -, -⟩
  · omega
  · have hr := hm.maintenance atoms delta notional bps pLo d
    rw [hp] at hr
    exact hr.spec_err (RealSpec.AccountingMod.maintenance_zero_price hs)

/-- A collateral value above `u64::MAX` is refused with `Overflow` (12). -/
theorem maintenance_value_overflow (hm : Refines m) {atoms : Std.U64} {delta : Std.I128}
    {notional : Std.U64} {bps : Std.U16} {pLo : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hp : pLo.val ≠ 0)
    (hq : U64_MAX < collateralValue atoms.val pLo.val s) :
    ∃ e, m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Err e) ∧
      m.code e = 12 :=
  (hm.maintenance atoms delta notional bps pLo d).spec_err
    (RealSpec.AccountingMod.maintenance_value_overflow hs hp hq)

/-- An equity above `i128::MAX` is refused with `Overflow` (12). -/
theorem maintenance_equity_overflow (hm : Refines m) {atoms : Std.U64} {delta : Std.I128}
    {notional : Std.U64} {bps : Std.U16} {pLo : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hp : pLo.val ≠ 0)
    (hq : collateralValue atoms.val pLo.val s ≤ U64_MAX)
    (he : I128_MAX < (collateralValue atoms.val pLo.val s : Int) + delta.val) :
    ∃ e, m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Err e) ∧
      m.code e = 12 :=
  (hm.maintenance atoms delta notional bps pLo d).spec_err
    (RealSpec.AccountingMod.maintenance_equity_overflow hs hp hq he)

/-- A requirement above `u64::MAX` is refused with `Overflow` (12). -/
theorem maintenance_requirement_overflow (hm : Refines m) {atoms : Std.U64} {delta : Std.I128}
    {notional : Std.U64} {bps : Std.U16} {pLo : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hp : pLo.val ≠ 0)
    (hq : collateralValue atoms.val pLo.val s ≤ U64_MAX)
    (he : (collateralValue atoms.val pLo.val s : Int) + delta.val ≤ I128_MAX)
    (hr : U64_MAX < requirement notional.val bps.val) :
    ∃ e, m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Err e) ∧
      m.code e = 12 :=
  (hm.maintenance atoms delta notional bps pLo d).spec_err
    (RealSpec.AccountingMod.maintenance_requirement_overflow hs hp hq he hr)

/-- A position whose equity is above the requirement is refused with `PositionAboveMaintenance`
    (108): it is not liquidated. -/
theorem maintenance_above (hm : Refines m) {atoms : Std.U64} {delta : Std.I128}
    {notional : Std.U64} {bps : Std.U16} {pLo : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hp : pLo.val ≠ 0)
    (hq : collateralValue atoms.val pLo.val s ≤ U64_MAX)
    (he : (collateralValue atoms.val pLo.val s : Int) + delta.val ≤ I128_MAX)
    (hr : requirement notional.val bps.val ≤ U64_MAX)
    (ha : (requirement notional.val bps.val : Int) <
      (collateralValue atoms.val pLo.val s : Int) + delta.val) :
    ∃ e, m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Err e) ∧
      m.code e = 108 :=
  (hm.maintenance atoms delta notional bps pLo d).spec_err
    (RealSpec.AccountingMod.maintenance_above hs hp hq he hr ha)

/-- The maintenance rule never protects a weaker position: a liquidation admitted on a position
    stays admitted when its allocated atoms, its low price (not 0) or its owner delta are lower, or
    its notional or maintenance rate higher with a requirement that still fits in `u64`; the equity
    it answers is then at most, the requirement at least, the ones before. -/
theorem maintenance_mono (hm : Refines m) {atoms atoms' : Std.U64} {delta delta' : Std.I128}
    {notional notional' : Std.U64} {bps bps' : Std.U16} {pLo pLo' : Std.U128} {d : Std.U8}
    {v : Std.I128 × Std.U64}
    (hv : m.validate_maintenance_liquidation_vnext atoms delta notional bps pLo d = ok (.Ok v))
    (ha : atoms'.val ≤ atoms.val) (hd : delta'.val ≤ delta.val) (hp : pLo'.val ≤ pLo.val)
    (hp0 : pLo'.val ≠ 0) (hn : notional.val ≤ notional'.val) (hb : bps.val ≤ bps'.val)
    (hr : requirement notional'.val bps'.val ≤ U64_MAX) :
    ∃ v', m.validate_maintenance_liquidation_vnext atoms' delta' notional' bps' pLo' d =
        ok (.Ok v') ∧ v'.1.val ≤ v.1.val ∧ v.2.val ≤ v'.2.val := by
  have hs := (hm.maintenance atoms delta notional bps pLo d).ok_spec hv
  obtain ⟨e', r', h', he, hr'⟩ := RealSpec.AccountingMod.maintenance_mono hs ha hd hp hp0 hn hb hr
  obtain ⟨v', hv', hvv⟩ := (hm.maintenance atoms' delta' notional' bps' pLo' d).spec_ok h'
  simp only [Prod.mk.injEq] at hvv
  obtain ⟨h1, h2⟩ := hvv
  exact ⟨v', hv', by omega, by omega⟩

/-! ### `validate_vault_ledger` -/

section Ledger
variable {l : LedgerModel}
open RealSpec.OpenAllocation (nonfree)

/-- The ledger check accepts exactly when the vault covers the recognized atoms and the ledger adds
    up: the vault holds at least the market's recognized raw atoms, and its seed, allocated user,
    backing and payable claim atoms sum to at most `u64::MAX` and to at most the recognized raw
    atoms. -/
theorem ledger_admitted (hl : LedgerRefines l) (g : l.G) (vault : Std.U64) :
    (∃ v, l.validate_vault_ledger g vault = ok (.Ok v)) ↔
      (l.rdG g).recognized ≤ vault.val ∧ nonfree (l.rdG g) ≤ RealSpec.OpenAllocation.U64_MAX ∧
        nonfree (l.rdG g) ≤ (l.rdG g).recognized := by
  have hr := hl.ledger g vault
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨h1, h2, h3, -⟩ := (RealSpec.AccountingMod.marketFree_ok_iff _ _ _).1 (hr.ok_spec hv)
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨v, hv, -⟩ :=
      hr.spec_ok ((RealSpec.AccountingMod.marketFree_ok_iff _ _ _).2 ⟨h1, h2, h3, rfl⟩)
    exact ⟨v, hv⟩

/-- An accepted ledger check answers the market's free atoms: with the seed, allocated user,
    backing and payable claim atoms they make up the recognized raw atoms. -/
theorem ledger_answer (hl : LedgerRefines l) {g : l.G} {vault v : Std.U64}
    (hv : l.validate_vault_ledger g vault = ok (.Ok v)) :
    v.val = (l.rdG g).recognized - nonfree (l.rdG g) ∧
      v.val + nonfree (l.rdG g) = (l.rdG g).recognized := by
  obtain ⟨-, -, h3, e⟩ :=
    (RealSpec.AccountingMod.marketFree_ok_iff _ _ _).1 ((hl.ledger g vault).ok_spec hv)
  exact ⟨e, by omega⟩

/-- A vault holding fewer raw atoms than the market recognizes is refused with
    `CollateralLedgerMismatch` (74). -/
theorem ledger_vault_short (hl : LedgerRefines l) {g : l.G} {vault : Std.U64}
    (h : vault.val < (l.rdG g).recognized) :
    ∃ e, l.validate_vault_ledger g vault = ok (.Err e) ∧ l.code e = 74 :=
  (hl.ledger g vault).spec_err (RealSpec.AccountingMod.marketFree_vault h)

/-- Otherwise, seed, allocated user, backing and payable claim atoms summing above `u64::MAX` are
    refused with `Overflow` (12). -/
theorem ledger_overflow (hl : LedgerRefines l) {g : l.G} {vault : Std.U64}
    (h1 : (l.rdG g).recognized ≤ vault.val)
    (h2 : RealSpec.OpenAllocation.U64_MAX < nonfree (l.rdG g)) :
    ∃ e, l.validate_vault_ledger g vault = ok (.Err e) ∧ l.code e = 12 :=
  (hl.ledger g vault).spec_err (RealSpec.AccountingMod.marketFree_overflow h1 h2)

/-- Otherwise, more of those atoms than recognized raw atoms are refused with
    `CollateralLedgerMismatch` (74). -/
theorem ledger_mismatch (hl : LedgerRefines l) {g : l.G} {vault : Std.U64}
    (h1 : (l.rdG g).recognized ≤ vault.val)
    (h2 : nonfree (l.rdG g) ≤ RealSpec.OpenAllocation.U64_MAX)
    (h3 : (l.rdG g).recognized < nonfree (l.rdG g)) :
    ∃ e, l.validate_vault_ledger g vault = ok (.Err e) ∧ l.code e = 74 :=
  (hl.ledger g vault).spec_err (RealSpec.AccountingMod.marketFree_mismatch h1 h2 h3)

end Ledger

end Headline.AccountingMod
