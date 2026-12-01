/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.QuoteCallers
public import Headline.CloseoutRefresh
public import Headline.Freeze
public import Headline.ConvertWide

/-!
# Headline theorems on the closeout refresh and the two terminal freezes with their conversion

Headline theorems on the extracted closeout refresh and the two terminal freezes with the
conversion they call (programs/engine at commit d8a4d29f), from `Interface.QuoteCallers`, the
headline theorems of `Headline/CloseoutRefresh.lean`, `Headline/FreezeCore.lean` and
`Headline/Freeze.lean`, and the closed form of the conversion in `Props/ConvertWide.lean`: no
hypothesis on what the conversion answers.

Rust source: `accounting/liquidation.rs`, `accounting/terminal.rs` and `convert.rs` under
`programs/engine/src` at commit d8a4d29f, as `Interface.QuoteCallers` gives it.

The theorems take the `Refines` statements of `Interface.QuoteCallers` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.QuoteCallers
open Interface.QuoteCallers ColadaEngineM ColadaEngineM.Convert RealSpec.ConvertWide
open Headline.ConvertWide (u64_le u128_le scale_err)
open RealSpec.CloseoutCap (narrow)

/-! ### The conversion's answer -/

/-- A value the conversion answers on `u64` atoms and a `u128` price implies decimals with a
    scale `s` and a nonzero price, and is the quote value of the atoms rounded down,
    `⌊atoms · price · 10^6 / (s · 2^64)⌋`. -/
theorem quote_value {a p d w : Nat} (ha : a ≤ U64_MAX) (hp : p ≤ U128_MAX)
    (h : quoteAnswer a p d = .ok w) :
    ∃ s, collateralScale d = .ok s ∧ p ≠ 0 ∧ w = a * p * E6 / (s * Q64) := by
  rcases scale_cases d with ⟨hs, -⟩ | ⟨s, hs, -, -⟩
  · rw [quoteAnswer, quoteE6FloorWide_dec hs] at h
    exact absurd h (by simp [Except.mapError])
  · by_cases hz : p = 0
    · subst hz
      rw [quoteAnswer, quoteE6FloorWide_zero hs] at h
      exact absurd h (by simp [Except.mapError])
    · rw [quoteAnswer, quoteE6FloorWide_ok ha hp hs hz] at h
      have hw : a * p * E6 / (s * Q64) = w := by simpa [Except.mapError] using h
      exact ⟨s, hs, hz, hw.symm⟩

/-- Decimals outside 6..9: the conversion answers the code of `InvalidDecimals` (72). -/
theorem quote_invalid_decimals (a p : Nat) {d : Nat} (hd : d < 6 ∨ 9 < d) :
    quoteAnswer a p d = .error 72 := by
  rw [quoteAnswer, quoteE6FloorWide_dec (scale_err hd)]; rfl

/-- Decimals in 6..9 and a zero price: the conversion answers the code of `ZeroPrice` (29). -/
theorem quote_zero_price (a : Nat) {d : Nat} (hd : 6 ≤ d ∧ d ≤ 9) : quoteAnswer a 0 d =
    .error 29 := by
  rcases scale_cases d with ⟨-, h⟩ | ⟨s, hs, -, -⟩
  · omega
  · rw [quoteAnswer, quoteE6FloorWide_zero hs]; rfl

/-! ### The closeout refresh -/

section Refresh
open RealSpec.CloseoutRefreshM
variable {m : RefModel}

/-- On every input, the refresh answers as `refresh` of the fields read and of the answer of the
    conversion on the margin's backing atoms, the lower collateral price of the last observation
    and the decimals. -/
theorem refresh_answer (h : RefRefines m) (mg : m.Mg) (s : m.S) (d : Std.U8) (em es : Std.U64) :
    m.toModel.Answer mg s (m.candidate_refresh_closeout_capacity_vnext mg s d em es)
      (refresh (quoteAnswer (m.backing mg).val (m.pLo s).val d.val)
          (m.toModel.inp mg s em es)) := by
  obtain ⟨x, hx, hq⟩ := h.quote mg s d
  have ha := h.base.refresh mg s d em es x hx
  rw [hq] at ha
  exact ha

/-- A candidate the refresh returns that is not the solvency account itself: the decimals have a
    scale `sc` and the lower price is not zero, and the candidate is the account at the next
    solvency revision, with every other field the refresh reads unchanged, holding a certificate
    that is ready exactly when the margin has no bad debt, absorbs the smaller of
    `⌊backing · pLo · 10^6 / (sc · 2^64)⌋` and `u64::MAX`, less the bad debt and floored at 0, and
    is accepted at the margin's revision and at the account's solvency revision, with the hash and
    the acceptance slot of the last observation. -/
theorem refresh_certificate (h : RefRefines m) {mg : m.Mg} {s : m.S} {d : Std.U8}
    {em es : Std.U64} {c : m.S}
    (hc : m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Ok c)) (hne : c ≠ s) :
    ∃ sc, collateralScale d.val = .ok sc ∧ (m.pLo s).val ≠ 0 ∧
      m.rd mg c = { m.rd mg s with
        solvencyRevision := (m.rd mg s).solvencyRevision + 1,
        cert := some ⟨decide ((m.rd mg s).badDebt = 0),
          min ((m.backing mg).val * (m.pLo s).val * E6 / (sc * Q64)) RealSpec.CloseoutCap.U64_MAX -
            (m.rd mg s).badDebt,
          (m.rd mg s).marginRevision, (m.rd mg s).solvencyRevision, true,
              (m.rd mg s).obsSlot⟩ } := by
  obtain ⟨x, w, hx, hw, hrd⟩ := Headline.CloseoutRefresh.fresh_certificate h.base hc hne
  obtain ⟨x', hx', hq⟩ := h.quote mg s d
  rw [hx] at hx'
  cases Result.ok_injective hx'
  rw [hw] at hq
  obtain ⟨sc, hs, hz, hv⟩ := quote_value (u64_le _) (u128_le _) hq.symm
  subst hv
  exact ⟨sc, hs, hz, hrd⟩

/-- Once the checks of the refresh pass (revisions, link, live account, observation hash),
    decimals outside 6..9 are refused with `InvalidDecimals` (72). -/
theorem refresh_invalid_decimals (h : RefRefines m) (mg : m.Mg) (s : m.S) (d : Std.U8)
    (em es : Std.U64) (hk : checks (m.toModel.inp mg s em es) = .ok ())
    (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.candidate_refresh_closeout_capacity_vnext mg s d em es =
        ok (.Err e) ∧ m.code e = 72 := by
  have ha := refresh_answer h mg s d em es
  have hr : refresh (quoteAnswer (m.backing mg).val (m.pLo s).val d.val)
      (m.toModel.inp mg s em es) = .error 72 := by
    rw [quote_invalid_decimals _ _ hd]; unfold refresh; rw [hk]
  rw [hr] at ha
  exact ha

/-- Once the checks of the refresh pass, decimals in 6..9 and a zero lower price are refused with
    `ZeroPrice` (29). -/
theorem refresh_zero_price (h : RefRefines m) (mg : m.Mg) (s : m.S) (d : Std.U8)
    (em es : Std.U64) (hk : checks (m.toModel.inp mg s em es) = .ok ())
    (hd : 6 ≤ d.val ∧ d.val ≤ 9) (hp : (m.pLo s).val = 0) :
    ∃ e, m.candidate_refresh_closeout_capacity_vnext mg s d em es =
        ok (.Err e) ∧ m.code e = 29 := by
  have ha := refresh_answer h mg s d em es
  have hr : refresh (quoteAnswer (m.backing mg).val (m.pLo s).val d.val)
      (m.toModel.inp mg s em es) = .error 29 := by
    rw [hp, quote_zero_price _ hd]; unfold refresh; rw [hk]
  rw [hr] at ha
  exact ha

end Refresh

/-! ### The terminal freeze -/

section Freeze
open RealSpec.FreezeCoreM
variable {m : FrzModel}

/-- On every input, the freeze answers as `freeze` of the fields read and of the answer of the
    conversion on the margin's backing atoms, the lower collateral price of the last observation
    and the decimals. -/
theorem freeze_answer (h : FrzRefines m) (mg : m.Mg) (s : m.S) (mi : Std.I64) (mc : Std.U32)
    (d : Std.U8) :
    m.toModel.Answer s (m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d)
      (freeze (quoteAnswer (m.backing mg).val (m.pLo s).val d.val) (m.toModel.inp mg s mi mc)) := by
  obtain ⟨x, hx, hq⟩ := h.quote mg s d
  have ha := h.base.freeze mg s mi mc d x hx
  rw [hq] at ha
  exact ha

/-- What the freeze writes: the decimals have a scale `sc` and the lower price is not zero; the
    terminal asset is `⌊backing · pLo · 10^6 / (sc · 2^64)⌋`, narrowed to 64 bits and capped at the
    terminal positive quote total; the coverage is that of the asset over the total; the terminal
    prices and the funding freeze slot are those of the last observation; the phase is
    `ClaimsReady`; the transition nonce and the solvency revision grow by 1, below `2^64`; and no
    other field changes. -/
theorem freeze_writes (h : FrzRefines m) {mg : m.Mg} {s c : m.S} {mi : Std.I64} {mc : Std.U32}
    {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Ok c)) :
    ∃ sc, collateralScale d.val = .ok sc ∧ (m.pLo s).val ≠ 0 ∧
      (m.frozen c).asset =
        min (narrow ((m.backing mg).val * (m.pLo s).val * E6 / (sc * Q64))) (m.rd mg s).total ∧
      (m.frozen c).coverage = coverage (m.frozen c).asset (m.rd mg s).total ∧
      (m.frozen c).pLo = (m.obs s).1 ∧ (m.frozen c).pHi = (m.obs s).2.1 ∧
      (m.frozen c).frozenAt = (m.obs s).2.2 ∧ (m.frozen c).claimsReady = true ∧
      (m.frozen c).nonce = (m.rd mg s).nonce + 1 ∧ (m.frozen c).nonce < 2 ^ 64 ∧
      (m.frozen c).revision = (m.rd mg s).revision + 1 ∧ (m.frozen c).revision < 2 ^ 64 ∧
      m.rest c = m.rest s := by
  obtain ⟨x, w, hx, hw, ha, rest⟩ := Headline.FreezeCore.writes h.base hc
  obtain ⟨x', hx', hq⟩ := h.quote mg s d
  rw [hx] at hx'
  cases Result.ok_injective hx'
  rw [hw] at hq
  obtain ⟨sc, hs, hz, hv⟩ := quote_value (u64_le _) (u128_le _) hq.symm
  subst hv
  exact ⟨sc, hs, hz, ha, rest⟩

/-- Once the checks of the freeze pass (link and the seventeen tests), decimals outside 6..9 are
    refused with `InvalidDecimals` (72). -/
theorem freeze_invalid_decimals (h : FrzRefines m) (mg : m.Mg) (s : m.S) (mi : Std.I64)
    (mc : Std.U32) (d : Std.U8) (hk : checks (m.toModel.inp mg s mi mc) = .ok ())
    (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Err e) ∧
      m.code e = 72 := by
  have ha := freeze_answer h mg s mi mc d
  have hr : freeze (quoteAnswer (m.backing mg).val (m.pLo s).val d.val)
      (m.toModel.inp mg s mi mc) = .error 72 := by
    rw [quote_invalid_decimals _ _ hd]; unfold freeze; rw [hk]
  rw [hr] at ha
  exact ha

/-- Once the checks of the freeze pass, decimals in 6..9 and a zero lower price are refused with
    `ZeroPrice` (29). -/
theorem freeze_zero_price (h : FrzRefines m) (mg : m.Mg) (s : m.S) (mi : Std.I64) (mc : Std.U32)
    (d : Std.U8) (hk : checks (m.toModel.inp mg s mi mc) = .ok ())
    (hd : 6 ≤ d.val ∧ d.val ≤ 9) (hp : (m.pLo s).val = 0) :
    ∃ e, m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Err e) ∧
      m.code e = 29 := by
  have ha := freeze_answer h mg s mi mc d
  have hr : freeze (quoteAnswer (m.backing mg).val (m.pLo s).val d.val)
      (m.toModel.inp mg s mi mc) = .error 29 := by
    rw [hp, quote_zero_price _ hd]; unfold freeze; rw [hk]
  rw [hr] at ha
  exact ha

end Freeze

/-! ### The freeze wrapper -/

section Wrap
open RealSpec.FreezeCoreM RealSpec.FreezeM
variable {m : WrapModel}

/-- On every input, the wrapper answers as `freezeW` of the fields read and of the answer of the
    conversion on the margin's backing atoms, the lower collateral price of the last observation
    and the decimals. -/
theorem wrap_answer (h : WrapRefines m) (mg : m.base.Mg) (s : m.base.S) (b : m.Bk) (p : m.Ps)
    (mi : Std.I64) (mc : Std.U32) (d : Std.U8) :
    m.base.Answer s (m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d)
      (freezeW (quoteAnswer (m.backing mg).val (m.pLo s).val d.val) (m.rdP b p)
        (m.base.inp mg s mi mc)) := by
  obtain ⟨x, hx, hq⟩ := h.quote mg s d
  have ha := Headline.Freeze.answer h.base mg s b p mi mc d x hx
  rw [hq] at ha
  exact ha

/-- What the wrapper writes, as the freeze: the decimals have a scale `sc` and the lower price is
    not zero; the terminal asset is `⌊backing · pLo · 10^6 / (sc · 2^64)⌋`, narrowed to 64 bits and
    capped at the terminal positive quote total; the coverage is that of the asset over the total;
    the terminal prices and the funding freeze slot are those of the last observation; the phase
    is `ClaimsReady`; the transition nonce and the solvency revision grow by 1, below `2^64`; and
    no other field changes. -/
theorem wrap_writes (h : WrapRefines m) {mg : m.base.Mg} {s c : m.base.S} {b : m.Bk} {p : m.Ps}
    {mi : Std.I64} {mc : Std.U32} {d : Std.U8}
    (hc : m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Ok c)) :
    ∃ sc, collateralScale d.val = .ok sc ∧ (m.pLo s).val ≠ 0 ∧
      (m.base.frozen c).asset =
        min (narrow ((m.backing mg).val * (m.pLo s).val * E6 / (sc * Q64))) (m.base.rd mg s).total ∧
      (m.base.frozen c).coverage = coverage (m.base.frozen c).asset (m.base.rd mg s).total ∧
      (m.base.frozen c).pLo = (m.base.obs s).1 ∧ (m.base.frozen c).pHi = (m.base.obs s).2.1 ∧
      (m.base.frozen c).frozenAt = (m.base.obs s).2.2 ∧ (m.base.frozen c).claimsReady = true ∧
      (m.base.frozen c).nonce = (m.base.rd mg s).nonce + 1 ∧ (m.base.frozen c).nonce < 2 ^ 64 ∧
      (m.base.frozen c).revision = (m.base.rd mg s).revision + 1 ∧
      (m.base.frozen c).revision < 2 ^ 64 ∧ m.base.rest c = m.base.rest s :=
  freeze_writes (m := m.core) h.core (Headline.Freeze.core_of_ok h.base hc).2

/-- With a bucket and a position that pass the tests, once the checks of the freeze pass,
    decimals outside 6..9 are refused with `InvalidDecimals` (72). -/
theorem wrap_invalid_decimals (h : WrapRefines m) (mg : m.base.Mg) (s : m.base.S) (b : m.Bk)
    (p : m.Ps) (mi : Std.I64) (mc : Std.U32) (d : Std.U8) (hsh : shape (m.rdP b p) = true)
    (hk : checks (m.base.inp mg s mi mc) = .ok ()) (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Err e) ∧
      m.base.code e = 72 := by
  rw [h.base.shape_core mg s b p mi mc d hsh]
  exact freeze_invalid_decimals (m := m.core) h.core mg s mi mc d hk hd

/-- With a bucket and a position that pass the tests, once the checks of the freeze pass,
    decimals in 6..9 and a zero lower price are refused with `ZeroPrice` (29). -/
theorem wrap_zero_price (h : WrapRefines m) (mg : m.base.Mg) (s : m.base.S) (b : m.Bk)
    (p : m.Ps) (mi : Std.I64) (mc : Std.U32) (d : Std.U8) (hsh : shape (m.rdP b p) = true)
    (hk : checks (m.base.inp mg s mi mc) = .ok ()) (hd : 6 ≤ d.val ∧ d.val ≤ 9)
    (hp : (m.pLo s).val = 0) :
    ∃ e, m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Err e) ∧
      m.base.code e = 29 := by
  rw [h.base.shape_core mg s b p mi mc d hsh]
  exact freeze_zero_price (m := m.core) h.core mg s mi mc d hk hd hp

end Wrap

end Headline.QuoteCallers
