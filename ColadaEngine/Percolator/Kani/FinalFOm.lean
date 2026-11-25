/-
  Harness 145 (`kani.rs:7682`), "INV after accrue_funding": the funding-rate update and the
  accrual write only the funding fields, which `canonical_inv` does not read.
-/
import ColadaEngine.Percolator.Kani.FinalFOl
import ColadaEngine.Percolator.Kani.Part3c

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- **A funding-rate update followed by a funding accrual keeps `canonical_inv`**
    (`colada.rs` `set_funding_rate_for_next_interval`, `accrue_funding`): both write only the
    stored rate, the global funding index and its slot, for every rate, slot and oracle price. -/
theorem canon_rate_accrue {M : Nat} {e e2 e3 : RiskEngine} {r : Int} {t o : Nat}
    (h : CanonInv M e) (hr : set_funding_rate_for_next_interval e r = .ok e2)
    (ha : accrue_funding e2 t o = .ok e3) : CanonInv M e3 := by
  unfold set_funding_rate_for_next_interval at hr
  split at hr
  · cases hr
  cases hr
  obtain ⟨fi, he⟩ := accrue_funding_shape ha
  rw [he]
  exact h

/-- **Harness 145 through "INV after accrue_funding"** (`kani.rs:7682`): the deposits and the
    opening trade keep `canonical_inv` (kernel evaluation, `kani145_prefix`), and so does the
    funding-rate update and the accrual at slot 100 for every `oracle_2` and every rate (the
    harness bounds them to `[8·10^5, 1.2·10^6]` and `(−50, 50)`; the proof needs no bound). -/
theorem kani145_through_accrue : ∃ e user lp, lifeSetup kaniFeeParams 50000 200000 =
      some (.ok (e, user, lp)) ∧ CanonInv 4 e ∧
    ∃ e', execute_trade 4 NoOpMatcher e lp user 10 1000000 100 = .ok e' ∧ CanonInv 4 e' ∧
      ∀ (r : Int) (o2 : Nat) e2 e3, set_funding_rate_for_next_interval e' r = .ok e2 →
        accrue_funding e2 100 o2 = .ok e3 → CanonInv 4 e3 := by
  obtain ⟨e, user, lp, hs, hc, e', ht, hc'⟩ := lifeCheck_sound kani145_prefix
  exact ⟨e, user, lp, hs, hc, e', ht, hc', fun _ _ _ _ hr ha => canon_rate_accrue hc' hr ha⟩

end ColadaEngine.Percolator.FO
