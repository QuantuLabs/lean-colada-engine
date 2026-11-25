/-
  `percolator/tests/kani.rs` harness 30 (`fast_valid_preserved_by_execute_trade`, kani.rs:1709):
  the fixture is concrete and the trade size ranges over the 198 non-zero values of
  `|delta| < 100`; every one of them is run by the kernel on the executable model at
  `MAX_ACCOUNTS = 4`, and Kani's `valid_state` (`KaniValid`, Kani/FinalFCGc2.lean) is checked
  before and after.
-/
import ColadaEngine.Percolator.Kani.FinalFL
import ColadaEngine.Percolator.Kani.FinalFCGc2

namespace ColadaEngine.Percolator.KaniFL
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- A kernel-checkable sufficient condition for `KaniValid 4`: the counters and cursors in range,
    a bitmap of at most one word whose bits 4..63 are clear, and the reserved-PnL clause on the
    four slots. -/
def validB (e : RiskEngine) : Bool :=
  decide (e.num_used_accounts ≤ 4) && decide (e.crank_cursor < 4) && decide (e.gc_cursor < 4) &&
  (decide (e.free_head = U16_MAX) || decide (e.free_head < 4)) && decide (e.used.size ≤ 1) &&
  (List.range 64).all (fun i => decide (i < 4) || !(e.used.getD (i / 64) 0).testBit (i % 64)) &&
  (List.range 4).all (fun i => !is_used 4 e i ||
    decide (((acct e i).reserved_pnl : Int) ≤ max (acct e i).pnl 0))

/-- Helper: the kernel-checkable condition implies `KaniValid 4`. -/
theorem validB_sound {e : RiskEngine} (h : validB e = true) : KaniValid 4 e := by
  simp only [validB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, fun i hi => ?_, fun i hu => ?_⟩
  · by_cases h64 : i < 64
    · rcases h6 i h64 with h | h
      · omega
      · exact h
    · have : e.used.size ≤ i / 64 := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none this]
      simp
  · have hi : i < 4 := by
      unfold is_used at hu
      split at hu
      · cases hu
      · omega
    rcases h7 i hi with h | h
    · rw [h] at hu; cases hu
    · exact h

/-- `kani.rs:1710–1716`: a user (slot 0) and an LP (slot 1, matcher `[1; 32]`) with capital
    100 000 each written directly, vault 200 000, then `sync_engine_aggregates`. -/
def h30Setup : Option (RiskEngine × Nat × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  let e := setCap (setCap e user 100000) lp 100000
  let e := { e with vault := 200000 }
  pure (syncAggregates e, user, lp)

/-- The harness's two assertions for one trade size. -/
def h30Ok (e : RiskEngine) (user lp : Nat) (delta : Int) : Bool :=
  match execute_trade 4 NoOpMatcher e lp user 0 1000000 delta with
  | .ok e' => validB e'
  | .error _ => false

/-- The whole harness over every admissible size. -/
def h30All : Bool :=
  match h30Setup with
  | some (e, user, lp) => validB e &&
      (List.range 99).all (fun k => h30Ok e user lp ((k : Int) + 1) && h30Ok e user lp (-((k : Int) + 1)))
  | none => false

/-- Every admissible trade size of harness 30 passes (kernel evaluation). -/
theorem h30All_true : h30All = true := by decide +kernel

/-- **Harness 30 holds for every trade size it admits**: on the harness's user/LP engine
    (capital 100 000 each), which satisfies `valid_state`, a trade of any non-zero size below 100
    units in either direction at price 10^6 succeeds and leaves `valid_state` true — no small trade
    between two well-capitalized accounts is refused, and none leaves the slab or a PnL
    reservation inconsistent. (`delta ≠ i128::MIN` of the harness is implied by `|delta| < 100`.) -/
theorem kani30_harness :
    ∃ e user lp, h30Setup = some (e, user, lp) ∧ KaniValid 4 e ∧
      ∀ delta : Int, delta ≠ 0 → delta.natAbs < 100 →
        ∃ e', execute_trade 4 NoOpMatcher e lp user 0 1000000 delta = .ok e' ∧ KaniValid 4 e' := by
  have h := h30All_true
  unfold h30All at h
  split at h
  · rename_i e user lp hs
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    obtain ⟨hv, hall⟩ := h
    refine ⟨e, user, lp, hs, validB_sound hv, fun delta h0 hlt => ?_⟩
    have key : h30Ok e user lp delta = true := by
      have hk : delta.natAbs - 1 < 99 := by omega
      obtain ⟨ha, hb⟩ := hall _ hk
      rcases Int.natAbs_eq delta with hd | hd
      · have : ((delta.natAbs - 1 : Nat) : Int) + 1 = delta := by omega
        rw [this] at ha; exact ha
      · have : -(((delta.natAbs - 1 : Nat) : Int) + 1) = delta := by omega
        rw [this] at hb; exact hb
    unfold h30Ok at key
    split at key
    · rename_i e' he
      exact ⟨e', he, validB_sound key⟩
    · cases key
  · cases h

end ColadaEngine.Percolator.KaniFL
