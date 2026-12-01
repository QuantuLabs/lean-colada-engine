/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleEvidence
public import Props.OracleEvidenceLayout

/-!
# Headline theorems on the extracted `layout` and `classic_live_depth` of `oracle/evidence.rs`

Headline theorems on the extracted `layout` and `classic_live_depth` of `oracle/evidence.rs`,
from `Interface.OracleEvidence.RefinesLayout`, `RefinesLiveDepth` and
`Props/OracleEvidenceLayout.lean`: both return on their domains, every refusal is
`InvalidAccountData`, and what an accepted geometry and an accepted depth satisfy.

The theorems take the `Refines` statements of `Interface.OracleEvidence` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleEvidenceLayout
open RealSpec.OracleEvidence Interface.OracleEvidence

theorem bytes_length (x : Slice Std.U8) : (bytes x).length = x.val.length := by
  simp [bytes]

/-! ## `layout` -/

/-- `layout` never panics for a feed of at most 10 rows in all on an account of at most
    10,485,760 bytes. -/
theorem layout_returns {m : Model} (h : RefinesLayout m) (x : Slice Std.U8) (n s : Std.Usize)
    (hns : n.val + s.val ≤ 10) (hx : x.val.length ≤ 10485760) :
    ∃ r, m.layout x n s = ok r := by
  obtain ⟨r, hr, -⟩ := h x n s hns hx
  exact ⟨r, hr⟩

/-- Every refusal of `layout` on that domain is `InvalidAccountData`. -/
theorem layout_refusal_code {m : Model} (h : RefinesLayout m) (x : Slice Std.U8)
    (n s : Std.Usize) (hns : n.val + s.val ≤ 10) (hx : x.val.length ≤ 10485760) (e : m.E)
    (he : m.layout x n s = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA :=
  Props.OracleEvidenceLayout.layout_error _ _ _ _
    (Interface.Refines.err_spec (h x n s hns hx) he)

/-- An accepted geometry: the membership records start at `rowsEnd n s` (the end of the rows) inside
    the account, the geometry has `n + s` rows, row `r` starts at `rowStart n r` (`1558 + 944 r` for
    the feed's rows, then the converter's rows after its 1,797-byte block), the converter starts at
    `1558 + 944 n`, and the slots from `n + s` to 9 are empty. -/
theorem layout_accepted {m : Model} (h : RefinesLayout m) (x : Slice Std.U8) (n s : Std.Usize)
    (hns : n.val + s.val ≤ 10) (hx : x.val.length ≤ 10485760) (g : m.Geo)
    (hg : m.layout x n s = ok (.Ok g)) :
    rowsEnd n.val s.val ≤ x.val.length ∧ (m.geom g).w = n.val + s.val ∧
      (m.geom g).converter = ROWS + ROW_LEN * n.val ∧
      (∀ r, r < n.val + s.val → ((m.geom g).rows[r]!).1 = rowStart n.val r) ∧
      (∀ r, n.val + s.val ≤ r → r < 10 →
        (m.geom g).rows[r]! = (0, 0) ∧ (m.geom g).members[r]! = 0) := by
  have hs := Interface.Refines.ok_spec (h x n s hns hx) hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := Props.OracleEvidenceLayout.layout_ok _ _ _ _ hs
  rw [bytes_length] at h1
  exact ⟨h1, h2, h3, fun r hr => h4 r hr (by omega), h5⟩

/-! ## `classic_live_depth` -/

/-- `classic_live_depth` never panics on an account of 651 to 10,485,760 bytes whose bytes 649 and
    650 (the feed's and the converter's row counts) add up to at most 10. -/
theorem classic_live_depth_returns {m : Model} (h : RefinesLiveDepth m) (x : Slice Std.U8)
    (h650 : 650 < x.val.length) (hx : x.val.length ≤ 10485760)
    (hns : (bytes x)[649]! + (bytes x)[650]! ≤ 10) :
    ∃ r, m.classic_live_depth x = ok r := by
  obtain ⟨r, hr, -⟩ := h x h650 hx hns
  exact ⟨r, hr⟩

/-- Every refusal of `classic_live_depth` on that domain is `InvalidAccountData`. -/
theorem classic_live_depth_refusal_code {m : Model} (h : RefinesLiveDepth m) (x : Slice Std.U8)
    (h650 : 650 < x.val.length) (hx : x.val.length ≤ 10485760)
    (hns : (bytes x)[649]! + (bytes x)[650]! ≤ 10) (e : m.E)
    (he : m.classic_live_depth x = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA :=
  Props.OracleEvidenceLayout.classicLiveDepth_error _ _
    (Interface.Refines.err_spec (h x h650 hx hns) he)

/-- An accepted depth: the account's layout is accepted, the mask (u64 at 294) is not zero, and the
    depth is from 1 to `2^128 - 1`. -/
theorem classic_live_depth_accepted {m : Model} (h : RefinesLiveDepth m) (x : Slice Std.U8)
    (h650 : 650 < x.val.length) (hx : x.val.length ≤ 10485760)
    (hns : (bytes x)[649]! + (bytes x)[650]! ≤ 10) (v : Std.U128)
    (hv : m.classic_live_depth x = ok (.Ok v)) :
    (∃ G, layout (bytes x) (bytes x)[649]! (bytes x)[650]! = .ok G) ∧ le (bytes x) 294 8 ≠ 0 ∧
      0 < v.val ∧ v.val ≤ 2 ^ 128 - 1 :=
  Props.OracleEvidenceLayout.classicLiveDepth_ok _ _
    (Interface.Refines.ok_spec (h x h650 hx hns) hv)

end Headline.OracleEvidenceLayout
