/-
  Proofs about the keeper crank, liquidation, warmup and funding specifications
  (`ColadaEngine/Percolator/{Crank,Liquidation,Warmup,Funding}.lean`). Every statement is about
  the executable definitions the differential test runs.
-/
import ColadaEngine.Percolator.Crank

namespace ColadaEngine.Percolator

open KeeperLocal

/-- Helper: truncating division never increases the magnitude. -/
theorem tdiv_natAbs_le (v : Int) (d : Nat) : (v.tdiv d).natAbs ≤ v.natAbs := by
  rw [Int.natAbs_tdiv]; exact Nat.div_le_self _ _

/-- Helper: truncating division by a nonnegative divisor stays between 0 and the dividend. -/
theorem tdiv_between (v d : Int) (hd : 0 ≤ d) :
    (0 ≤ v → 0 ≤ v.tdiv d ∧ v.tdiv d ≤ v) ∧ (v < 0 → v ≤ v.tdiv d ∧ v.tdiv d ≤ 0) := by
  constructor
  · intro h; exact ⟨Int.tdiv_nonneg h hd, Int.tdiv_le_self _ h⟩
  · intro h
    have h1 := Int.tdiv_nonneg (a := -v) (b := d) (by omega) hd
    have h2 := Int.tdiv_le_self (a := -v) d (by omega)
    rw [Int.neg_tdiv] at h1 h2
    omega

/-- Helper: truncating division keeps an `i128` value in range. -/
theorem tdiv_inI (v d : Int) (hd : 0 ≤ d) (h : InI 128 v) : InI 128 (v.tdiv d) := by
  have ⟨h1, h2⟩ := tdiv_between v d hd
  unfold InI at *
  by_cases hv : 0 ≤ v
  · have := h1 hv; omega
  · have := h2 (by omega); omega

/-- The mark PnL is exactly `(oracle − entry) × pos / 10^6`, truncated toward zero, for longs
    and shorts alike, and it fails with `Overflow` exactly when that `i128` product overflows:
    nobody is marked at any other value. Preconditions: `pos` is an `i128` other than
    `i128::MIN` (every position is written by `execute_trade`, which bounds it by
    `MAX_POSITION_ABS = 10^20`, `colada.rs:3161`); `entry`, `oracle` are `u64` (their Rust type). -/
theorem mark_pnl_exact (pos : Int) (entry oracle : Nat)
    (hpos : InI 128 pos) (hmin : pos ≠ I128_MIN) (he : InU 64 entry) (ho : InU 64 oracle) :
    mark_pnl_for_position pos entry oracle =
      if InI 128 (((oracle : Int) - entry) * pos) then
        .ok ((((oracle : Int) - entry) * pos).tdiv 1000000)
      else .error .Overflow := by
  unfold InU at he ho
  have hsub1 : i128_sat_sub (oracle : Int) (entry : Int) = (oracle : Int) - entry := by
    unfold i128_sat_sub satI; split <;> (try split) <;> omega
  have hsub2 : i128_sat_sub (entry : Int) (oracle : Int) = (entry : Int) - oracle := by
    unfold i128_sat_sub satI; split <;> (try split) <;> omega
  have habs : saturating_abs_i128 pos = (pos.natAbs : Int) := by
    unfold saturating_abs_i128; simp [hmin]
  unfold mark_pnl_for_position
  by_cases h0 : pos = 0
  · subst h0; simp [InI]
  · simp only [h0, ite_false, habs]
    have hprod : ∀ d : Int, (if pos > 0 then (oracle : Int) - entry else (entry : Int) - oracle) * (pos.natAbs : Int) = ((oracle : Int) - entry) * pos := by
      intro d
      by_cases hp : pos > 0
      · simp only [hp, ite_true]; congr 1; omega
      · simp only [hp, ite_false]
        have : (pos.natAbs : Int) = -pos := by omega
        rw [this, Int.mul_neg, ← Int.neg_mul, Int.neg_sub]
    have hd : (if pos > 0 then i128_sat_sub (oracle : Int) entry else i128_sat_sub (entry : Int) oracle)
        = (if pos > 0 then (oracle : Int) - entry else (entry : Int) - oracle) := by
      split <;> simp [hsub1, hsub2]
    rw [hd]
    simp only [i128_checked_mul, hprod 0]
    by_cases hin : InI 128 (((oracle : Int) - entry) * pos)
    · have hc0 : chkI 128 (((oracle : Int) - entry) * pos) = some (((oracle : Int) - entry) * pos) := by
        unfold InI at hin; unfold chkI; rw [if_pos hin]
      have := tdiv_inI ((((oracle : Int) - entry) * pos)) 1000000 (by decide) hin
      unfold InI at this
      have hc : chkI 128 ((((oracle : Int) - entry) * pos).tdiv 1000000)
          = some ((((oracle : Int) - entry) * pos).tdiv 1000000) := by
        unfold chkI; rw [if_pos this]
      simp [hc0, hin, i128_checked_div, hc]
    · have hc0 : chkI 128 (((oracle : Int) - entry) * pos) = none := by
        unfold InI at hin; unfold chkI; rw [if_neg hin]
      simp [hc0, hin]
/-- Helper: a successful `checked_*` returns the exact result. -/
theorem chkI_some {w : Nat} {x r : Int} (h : chkI w x = some r) : r = x ∧ InI w x := by
  unfold chkI at h; split at h <;> simp_all [InI]

/-- Helper. -/
theorem i128_checked_mul_some {a b r : Int} (h : i128_checked_mul a b = some r) : r = a * b :=
  (chkI_some h).1
/-- Helper. -/
theorem KeeperLocal.i128_checked_add_some {a b r : Int} (h : i128_checked_add a b = some r) : r = a + b :=
  (chkI_some h).1
/-- Helper. -/
theorem KeeperLocal.i128_checked_sub_some {a b r : Int} (h : i128_checked_sub a b = some r) : r = a - b :=
  (chkI_some h).1
/-- Helper. -/
theorem i128_checked_div_some {a b r : Int} (h : i128_checked_div a b = some r) : r = a.tdiv b := by
  unfold i128_checked_div at h; split at h
  · simp at h
  · exact (chkI_some h).1

/-- Helper: on a nonnegative dividend truncating division is floor division. -/
theorem tdiv_nonneg_eq (v : Int) (h : 0 ≤ v) : v.tdiv 1000000 = v / 1000000 := by
  rw [Int.tdiv_eq_ediv]; simp [h]

/-- Funding rounds against the account, by less than one unit: the payment charged for a
    position `p` and an index move `d` is `⌈p·d / 10^6⌉` (a payer pays at least the exact amount,
    a receiver receives at most the exact amount). No precondition. -/
theorem funding_payment_bounds (p d pay : Int) (h : funding_payment p d = some pay) :
    p * d ≤ 1000000 * pay ∧ 1000000 * pay < p * d + 1000000 := by
  unfold funding_payment at h
  cases hm : i128_checked_mul p d with
  | none => simp [hm] at h
  | some raw =>
    have hraw := i128_checked_mul_some hm
    simp only [hm, bind, Option.bind] at h
    by_cases hp : raw > 0
    · simp only [hp, if_true] at h
      cases ha : i128_checked_add raw 999999 with
      | none => simp [ha] at h
      | some r =>
        have hr := i128_checked_add_some ha
        simp only [ha] at h
        have := i128_checked_div_some h
        rw [tdiv_nonneg_eq _ (by omega)] at this
        omega
    · simp only [hp, if_false] at h
      have := i128_checked_div_some h
      have hn := Int.neg_tdiv (-raw) 1000000
      rw [Int.neg_neg] at hn
      rw [tdiv_nonneg_eq (-raw) (by omega)] at hn
      omega

/-- A long and a short of the same size, marked at the same entry and oracle, gain and lose
    exactly the same amount: their marks sum to zero, so the pair creates no PnL. Preconditions as
    in `mark_pnl_exact`. -/
theorem mark_pnl_long_short_sum (q : Int) (entry oracle : Nat) (a b : Int)
    (hq : InI 128 q) (hmin : q ≠ I128_MIN) (he : InU 64 entry) (ho : InU 64 oracle)
    (ha : mark_pnl_for_position q entry oracle = .ok a)
    (hb : mark_pnl_for_position (-q) entry oracle = .ok b) : a + b = 0 := by
  have hq' : InI 128 (-q) := by unfold InI at *; simp [I128_MIN] at hmin; omega
  have hmin' : -q ≠ I128_MIN := by unfold InI at hq; simp [I128_MIN]; omega
  rw [mark_pnl_exact q entry oracle hq hmin he ho] at ha
  rw [mark_pnl_exact (-q) entry oracle hq' hmin' he ho] at hb
  split at ha <;> split at hb <;> simp at ha hb
  subst ha; subst hb
  rw [Int.mul_neg, Int.neg_tdiv]; omega

/-- A long and a short of the same size pay, together, 0 or 1 unit for the same index move:
    funding never pays the pair more than it charges it (the Kani harness
    `funding_p3_bounded_drift_between_opposite_positions` allowed a drift of 2 on |pos| < 100,
    |ΔF| < 1000). No precondition. -/
theorem funding_pair_sum (q d pa pb : Int)
    (ha : funding_payment q d = some pa) (hb : funding_payment (-q) d = some pb) :
    0 ≤ pa + pb ∧ pa + pb ≤ 1 := by
  have h1 := funding_payment_bounds q d pa ha
  have h2 := funding_payment_bounds (-q) d pb hb
  rw [Int.neg_mul] at h2
  omega

/-- For any set of positions settled against the same index move, the total charged is at
    least the exact total `Σp·d / 10^6` and exceeds it by less than one unit per account. -/
theorem funding_list_sum (d : Int) :
    ∀ (l : List (Int × Int)), (∀ x ∈ l, funding_payment x.1 d = some x.2) →
      (l.map Prod.fst).sum * d ≤ 1000000 * (l.map Prod.snd).sum ∧
      1000000 * (l.map Prod.snd).sum ≤ (l.map Prod.fst).sum * d + 999999 * l.length
  | [], _ => by simp
  | x :: l, h => by
    have ih := funding_list_sum d l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hb := funding_payment_bounds x.1 d x.2 (h x List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.add_mul]
    have : (999999 : Int) * ((l.length + 1 : Nat) : Int) = 999999 * l.length + 999999 := by
      omega
    rw [this]
    constructor <;> omega

/-- Funding is zero-sum up to rounding against the accounts: when the positions net to zero
    (every trade has a long and a short side), the accounts together pay between 0 and
    `0.999999 × n` units for `n` accounts — the vault never pays out more than it collects. -/
theorem funding_zero_sum (d : Int) (l : List (Int × Int)) (hsum : (l.map Prod.fst).sum = 0)
    (h : ∀ x ∈ l, funding_payment x.1 d = some x.2) :
    0 ≤ (l.map Prod.snd).sum ∧ 1000000 * (l.map Prod.snd).sum ≤ 999999 * l.length := by
  have := funding_list_sum d l h
  rw [hsum, Int.zero_mul] at this
  omega

/-- Helper. -/
theorem KeeperLocal.setAcct_size (e : RiskEngine) (idx : Nat) (a : Account) :
    (setAcct e idx a).accounts.size = e.accounts.size := by simp [setAcct]

/-- Helper. -/
theorem KeeperLocal.acct_setAcct_same (e : RiskEngine) (idx : Nat) (a : Account) (h : idx < e.accounts.size) :
    acct (setAcct e idx a) idx = a := by
  simp [acct, setAcct, Array.getD_eq_getD_getElem?, h]

/-- Helper: writing back an account unchanged is a no-op. -/
theorem setAcct_acct_self (e : RiskEngine) (idx : Nat) : setAcct e idx (acct e idx) = e := by
  unfold setAcct acct
  have : e.accounts.setIfInBounds idx (e.accounts.getD idx default) = e.accounts := by
    by_cases h : idx < e.accounts.size
    · have h1 : e.accounts.getD idx default = e.accounts[idx] := by
        simp [Array.getD_eq_getD_getElem?, h]
      rw [h1]
      apply Array.ext
      · simp
      · intro j h1 h2
        rw [Array.getElem_setIfInBounds]
        all_goals (try split) <;> simp_all
    · simp [Array.setIfInBounds, h]
  rw [this]

/-- Helper: `set_pnl` touches neither the funding index nor the bitmap nor the slab size. -/
theorem set_pnl_frame (e : RiskEngine) (idx : Nat) (p : Int) :
    (set_pnl e idx p).funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧
    (set_pnl e idx p).used = e.used ∧
    (set_pnl e idx p).accounts.size = e.accounts.size := by
  simp [set_pnl, setAcct]

/-- Helper: a successful funding settlement ends by snapshotting the global index. -/
theorem settle_account_funding_shape (e e1 : RiskEngine) (idx : Nat)
    (h : settle_account_funding e idx = .ok e1) :
    ∃ e0 : RiskEngine, e0.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧ e0.used = e.used ∧
      e0.accounts.size = e.accounts.size ∧
      e1 = setAcct e0 idx { acct e0 idx with funding_index := e.funding_index_qpb_e6 } := by
  unfold settle_account_funding at h
  dsimp only at h
  cases hs : i128_checked_sub e.funding_index_qpb_e6 (acct e idx).funding_index with
  | none => simp [hs] at h
  | some delta_f =>
    simp only [hs] at h
    by_cases hc : delta_f ≠ 0 ∧ (acct e idx).position_size ≠ 0
    · rw [if_pos hc] at h
      cases hp : funding_payment (acct e idx).position_size delta_f with
      | none => simp [hp] at h
      | some payment =>
        cases hq : i128_checked_sub (acct e idx).pnl payment with
        | none => simp [hp, hq] at h
        | some new_pnl =>
          simp [hp, hq] at h
          exact ⟨_, (set_pnl_frame e idx new_pnl).1, (set_pnl_frame e idx new_pnl).2.1,
            (set_pnl_frame e idx new_pnl).2.2, h.symm⟩
    · rw [if_neg hc] at h
      simp at h
      exact ⟨e, rfl, rfl, rfl, h.symm⟩

/-- Settling funding twice in a row charges nothing the second time: `touch_account` is
    idempotent (unbounded version of Kani's `funding_p1_settlement_idempotent`). Precondition:
    `idx < accounts.size`, which holds for every used slot under `RiskEngine.WF`
    (`is_used` requires `idx < MAX_ACCOUNTS = accounts.size`). -/
theorem touch_account_idempotent (M : Nat) (e e1 : RiskEngine) (idx : Nat)
    (hsz : idx < e.accounts.size) (h : touch_account M e idx = .ok e1) :
    touch_account M e1 idx = .ok e1 := by
  unfold touch_account at h ⊢
  split at h
  · simp at h
  · rename_i hused
    obtain ⟨e0, hfi, hused0, hsz0, rfl⟩ := settle_account_funding_shape e e1 idx h
    have hsz0' : idx < e0.accounts.size := by omega
    have husedEq : is_used M (setAcct e0 idx { acct e0 idx with funding_index := e.funding_index_qpb_e6 }) idx = is_used M e idx := by
      simp [is_used, setAcct, hused0]
    rw [husedEq, if_neg hused]
    unfold settle_account_funding
    simp only [acct_setAcct_same _ _ _ hsz0']
    have hg : (setAcct e0 idx { acct e0 idx with funding_index := e.funding_index_qpb_e6 }).funding_index_qpb_e6 = e.funding_index_qpb_e6 := by
      simp [setAcct, hfi]
    simp only [hg, i128_checked_sub, chkI]
    have hin : -(2:Int) ^ (128 - 1) ≤ e.funding_index_qpb_e6 - e.funding_index_qpb_e6 ∧ e.funding_index_qpb_e6 - e.funding_index_qpb_e6 < (2:Int) ^ (128 - 1) := by
      constructor <;> simp
    simp only [Int.sub_self] at hin ⊢
    simp
    rw [acct_setAcct_same _ _ _ hsz0']
    have : ∀ (s : RiskEngine) (a : Account), setAcct (setAcct s idx a) idx a = setAcct s idx a := by
      intro s a; simp [setAcct, Array.setIfInBounds_setIfInBounds]
    exact this _ _

/-- Helper. -/
theorem u64_sat_sub_eq_zero {a b : Nat} : u64_sat_sub a b = 0 ↔ a ≤ b := by
  unfold u64_sat_sub satU
  constructor
  · intro h; split at h <;> (try split at h) <;> omega
  · intro h; split <;> (try split) <;> omega

/-- Every successful accrual leaves `last_funding_slot = now_slot`. -/
theorem accrue_funding_sets_last_slot (e e' : RiskEngine) (now o : Nat)
    (h : accrue_funding e now o = .ok e') : e'.last_funding_slot = now := by
  unfold accrue_funding at h
  dsimp only at h
  by_cases h1 : now < e.last_funding_slot
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : u64_sat_sub now e.last_funding_slot = 0
    · rw [if_pos h2] at h; cases h
      have := u64_sat_sub_eq_zero.mp h2; omega
    · rw [if_neg h2] at h
      by_cases h3 : o = 0 ∨ o > MAX_ORACLE_PRICE
      · rw [if_pos h3] at h; cases h
      · rw [if_neg h3] at h
        cases hv : validate_funding_rate e e.funding_rate_bps_per_slot_last with
        | error => rw [hv] at h; cases h
        | ok u =>
          cases u
          rw [hv] at h
          dsimp only at h
          by_cases h4 : u64_sat_sub now e.last_funding_slot > FUNDING_MAX_DT
          · rw [if_pos h4] at h
            by_cases h5 : e.funding_rate_bps_per_slot_last = 0
            · rw [if_pos h5] at h; cases h; rfl
            · rw [if_neg h5] at h; cases h
          · rw [if_neg h4] at h
            cases hd : funding_delta (↑o) e.funding_rate_bps_per_slot_last ↑(u64_sat_sub now e.last_funding_slot) with
            | none => rw [hd] at h; cases h
            | some delta =>
              rw [hd] at h
              dsimp only at h
              cases ha : i128_checked_add e.funding_index_qpb_e6 delta with
              | none => rw [ha] at h; cases h
              | some fi => rw [ha] at h; cases h; rfl

/-- Accruing funding a second time at the same slot is a no-op (whatever oracle price is
    passed): nobody can be charged twice for the same interval. No precondition. -/
theorem accrue_funding_twice (e e' : RiskEngine) (now o o' : Nat)
    (h : accrue_funding e now o = .ok e') : accrue_funding e' now o' = .ok e' := by
  have hl := accrue_funding_sets_last_slot e e' now o h
  unfold accrue_funding
  rw [hl]
  have : u64_sat_sub now now = 0 := u64_sat_sub_eq_zero.mpr (Nat.le_refl _)
  simp [this]

/-- Helper: the vested amount is monotone in elapsed slots. -/
theorem warmup_cap_mono (e : RiskEngine) (a s t1 t2 : Nat) (h : t1 ≤ t2) :
    warmup_cap_for e a s t1 ≤ warmup_cap_for e a s t2 := by
  unfold warmup_cap_for
  have hm : mul_u128 s t1 ≤ mul_u128 s t2 := by
    unfold mul_u128 u128_sat_mul satU
    have := Nat.mul_le_mul_left s h
    split <;> split <;> (try split) <;> (try split) <;> omega
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · split
      · exact Nat.le_refl _
      · omega
    · split
      · omega
      · omega

/-- Withdrawable profit never decreases as the clock advances (unbounded version of Kani's
    `i5_warmup_monotonicity`, which assumed pnl < 10^4 and slots < 200). No precondition. -/
theorem withdrawable_pnl_mono (e : RiskEngine) (a : Account) (s1 s2 : Nat) (h : s1 ≤ s2) :
    withdrawable_pnl { e with current_slot := s1 } a ≤ withdrawable_pnl { e with current_slot := s2 } a := by
  unfold withdrawable_pnl
  dsimp only
  have h1 : u64_sat_sub s1 a.warmup_started_at_slot ≤ u64_sat_sub s2 a.warmup_started_at_slot := by
    unfold u64_sat_sub satU
    split <;> split <;> (try split) <;> (try split) <;> omega
  have := warmup_cap_mono { e with current_slot := s2 } (sub_u128 (clamp_pos_i128 a.pnl) a.reserved_pnl)
    a.warmup_slope_per_step _ _ h1
  have hw : ∀ x y z, warmup_cap_for { e with current_slot := x } y z = warmup_cap_for { e with current_slot := s2 } y z := by
    intro x y z; rfl
  rw [hw]
  omega

/-- Withdrawable profit never exceeds the account's positive PnL (unbounded version of
    `i5_warmup_bounded_by_pnl`). Precondition: positive PnL fits `u128` (it is `≤ i128::MAX`). -/
theorem withdrawable_pnl_le_pos (e : RiskEngine) (a : Account) (hr : InU 128 (clamp_pos_i128 a.pnl)) :
    withdrawable_pnl e a ≤ clamp_pos_i128 a.pnl := by
  unfold withdrawable_pnl sub_u128 u128_sat_sub satU
  unfold InU at hr
  dsimp only
  split <;> (try split) <;> omega

/-- Helper: a saturating product is at most the exact product. -/
theorem KeeperLocal.mul_u128_le (a b : Nat) : mul_u128 a b ≤ a * b := by
  unfold mul_u128 u128_sat_mul satU; split <;> (try split) <;> omega

/-- Helper. -/
theorem chkU_some {w x : Nat} {y : Int} (h : chkU w y = some x) : (x : Int) = y := by
  unfold chkU at h; split at h <;> simp_all; omega

/-- Arithmetic core: `r·P·t < E·10^10` implies the margin requirement of `r` at price `P` and `t` bps is below `E`. -/
theorem margin_below_of_lt (r P t E : Nat) (h : r * (P * t) < E * 10000000000) :
    mul_u128 (mul_u128 r P / 1000000) t / 10000 < E := by
  have h1 : mul_u128 r P / 1000000 ≤ r * P / 1000000 := Nat.div_le_div_right (mul_u128_le r P)
  have h2 : mul_u128 (mul_u128 r P / 1000000) t ≤ (r * P / 1000000) * t :=
    Nat.le_trans (mul_u128_le _ _) (Nat.mul_le_mul_right t h1)
  have h3 : (r * P / 1000000) * 1000000 ≤ r * P := Nat.div_mul_le_self _ _
  have h4 : (r * P / 1000000) * t * 1000000 < (E * 10000) * 1000000 := by
    have : (r * P / 1000000) * t * 1000000 = ((r * P / 1000000) * 1000000) * t := by
      rw [Nat.mul_assoc, Nat.mul_comm t, ← Nat.mul_assoc]
    rw [this]
    have h5 := Nat.mul_le_mul_right t h3
    have h6 : r * P * t = r * (P * t) := Nat.mul_assoc _ _ _
    omega
  have h7 : (r * P / 1000000) * t < E * 10000 := Nat.lt_of_mul_lt_mul_right h4
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  omega

/-- Helper. -/
theorem u128_checked_mul_some {a b x : Nat} (h : u128_checked_mul a b = some x) : x = a * b := by
  have := chkU_some h; omega

/-- Helper: `|pos|` as computed by `saturating_abs_i128` is below `2^127`, and nonzero for a nonzero position. -/
theorem sat_abs_bounds (v : Int) (h : InI 128 v) :
    (saturating_abs_i128 v).toNat ≤ 2 ^ 127 - 1 ∧ (v ≠ 0 → 0 < (saturating_abs_i128 v).toNat) := by
  unfold saturating_abs_i128 InI at *
  by_cases hv : v = I128_MIN
  · rw [if_pos hv]; simp only [I128_MAX, I128_MIN] at *; omega
  · rw [if_neg hv]; simp only [I128_MAX, I128_MIN] at *; omega

/-- The liquidation amount never exceeds the position and is at least one unit; a full close
    closes exactly the position; a partial close leaves at least `min_liquidation_abs` and a
    remainder whose margin requirement at `maintenance + buffer` bps is strictly below the
    account's MTM equity before the close. Precondition: the position is an `i128`
    (`Account.WF`). -/
theorem liquidation_close_amount_spec (e : RiskEngine) (a : Account) (o c : Nat) (full : Bool)
    (hpos : InI 128 a.position_size)
    (h : compute_liquidation_close_amount e a o = (c, full)) :
    c ≤ (saturating_abs_i128 a.position_size).toNat ∧
    ((saturating_abs_i128 a.position_size).toNat ≠ 0 → 0 < c) ∧
    (full = true → c = (saturating_abs_i128 a.position_size).toNat) ∧
    (full = false → (saturating_abs_i128 a.position_size).toNat ≠ 0 →
      c < (saturating_abs_i128 a.position_size).toNat ∧
      e.params.min_liquidation_abs ≤ (saturating_abs_i128 a.position_size).toNat - c ∧
      mul_u128 (mul_u128 ((saturating_abs_i128 a.position_size).toNat - c) o / 1000000)
          (u64_sat_add e.params.maintenance_margin_bps e.params.liquidation_buffer_bps) / 10000 <
        account_equity_mtm_at_oracle e a o) := by
  have hAb := (sat_abs_bounds _ hpos).1
  simp only [compute_liquidation_close_amount] at h
  generalize (saturating_abs_i128 a.position_size).toNat = A at *
  generalize u64_sat_add e.params.maintenance_margin_bps e.params.liquidation_buffer_bps = T at *
  generalize account_equity_mtm_at_oracle e a o = E at *
  generalize hn : u128_checked_mul E 10000000000 = on at h
  generalize hd : u128_checked_mul o T = od at h
  split at h
  · rename_i h0; cases h; subst h0; exact ⟨Nat.le_refl _, fun h => absurd rfl h, fun h => absurd h (by decide), fun _ h => absurd rfl h⟩
  · rename_i h0
    cases on with
    | none => simp only at h; cases h; exact ⟨Nat.le_refl _, fun h => Nat.pos_of_ne_zero h, fun _ => rfl, fun h => absurd h (by decide)⟩
    | some num =>
      have hnum := u128_checked_mul_some hn
      cases od with
      | none => simp only at h; cases h; exact ⟨Nat.le_refl _, fun h => Nat.pos_of_ne_zero h, fun _ => rfl, fun h => absurd h (by decide)⟩
      | some den =>
        have hden := u128_checked_mul_some hd
        simp only at h
        generalize hs0 : min (num / den) A = s0 at h
        generalize hs : (if s0 > 0 then s0 - 1 else s0) = s at h
        by_cases hz : den = 0
        · simp only [hz, ↓reduceIte] at h; cases h; exact ⟨Nat.le_refl _, fun h => Nat.pos_of_ne_zero h, fun _ => rfl, fun h => absurd h (by decide)⟩
        · simp only [hz, ↓reduceIte] at h
          have hs0le : s0 ≤ A := by rw [← hs0]; exact Nat.min_le_right _ _
          have hsle : s ≤ A - 1 ∨ s = 0 := by
            rw [← hs]; split <;> omega
          have hc : u128_sat_sub A s = A - s := by
            unfold u128_sat_sub satU; split <;> (try split) <;> omega
          have hrem : u128_sat_sub A (A - s) = s := by
            unfold u128_sat_sub satU; split <;> (try split) <;> omega
          rw [hc, hrem] at h
          by_cases hm : s < e.params.min_liquidation_abs
          · simp only [hm, ↓reduceIte] at h; cases h; exact ⟨Nat.le_refl _, fun h => Nat.pos_of_ne_zero h, fun _ => rfl, fun h => absurd h (by decide)⟩
          · simp only [hm, ↓reduceIte] at h
            cases h
            refine ⟨by omega, by omega, ?_, ?_⟩
            · intro hf; simpa using hf
            · intro hf _
              have hne : A - s ≠ A := by simpa using hf
              have hspos : s ≠ 0 := by omega
              have hs0pos : s0 > 0 := by
                rw [← hs] at hspos; split at hspos <;> omega
              have hs' : s = s0 - 1 := by rw [← hs, if_pos hs0pos]
              have hrest : A - (A - s) = s := by omega
              refine ⟨by omega, by omega, ?_⟩
              rw [hrest]
              apply margin_below_of_lt
              have hle : s0 ≤ num / den := by rw [← hs0]; exact Nat.min_le_left _ _
              have h1 : (s + 1) * den ≤ num :=
                (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).mp (by omega)
              rw [Nat.add_mul, Nat.one_mul, hden, hnum] at h1
              omega

/-- Helper: a position marked at its own entry price has zero mark PnL. -/
theorem mark_pnl_at_entry (p : Int) (o : Nat) : mark_pnl_for_position p o o = .ok 0 := by
  unfold mark_pnl_for_position
  have h0 : i128_sat_sub (o : Int) (o : Int) = 0 := by simp [i128_sat_sub, satI]
  split
  · rfl
  · simp only [h0, ite_self, Int.zero_mul, i128_checked_mul, chkI, i128_checked_div]
    simp

/-- Helper: once the entry is the oracle, MTM equity does not depend on the position size. -/
theorem equity_at_entry_indep (e : RiskEngine) (a : Account) (o : Nat) (p : Int)
    (he : a.entry_price = o) :
    account_equity_mtm_at_oracle e { a with position_size := p } o =
      account_equity_mtm_at_oracle e a o := by
  unfold account_equity_mtm_at_oracle
  simp only [he, mark_pnl_at_entry]

/-- After `touch_account_for_liquidation` has set the entry to the oracle, the position left by
    a partial liquidation (`oracle_close_position_slice_core` writes exactly this sign and size)
    is above the `maintenance + buffer` margin at the pre-close equity: a partial liquidation
    never leaves a position that is immediately liquidatable again — before the liquidation fee
    (the fee can break it; see the fallback at `colada.rs:2296–2316`). Preconditions: `pos` is an
    `i128`; `entry = oracle` (written by `settle_mark_to_oracle_best_effort`, `colada.rs:2596`). -/
theorem liquidation_remainder_meets_target (e : RiskEngine) (a : Account) (o c : Nat)
    (hpos : InI 128 a.position_size) (he : a.entry_price = o)
    (h : compute_liquidation_close_amount e a o = (c, false))
    (hne : a.position_size ≠ 0) :
    is_above_margin_bps_mtm e
      { a with position_size :=
          if a.position_size > 0 then (((saturating_abs_i128 a.position_size).toNat - c : Nat) : Int)
          else -(((saturating_abs_i128 a.position_size).toNat - c : Nat) : Int) } o
      (u64_sat_add e.params.maintenance_margin_bps e.params.liquidation_buffer_bps) = true := by
  have ⟨hAle, hApos⟩ := sat_abs_bounds _ hpos
  have hA := hApos hne
  obtain ⟨_, _, _, hf⟩ := liquidation_close_amount_spec e a o c false hpos h
  obtain ⟨_, _, hm⟩ := hf rfl (by omega)
  unfold is_above_margin_bps_mtm
  rw [equity_at_entry_indep e a o _ he]
  generalize (saturating_abs_i128 a.position_size).toNat = A at *
  have hab : (saturating_abs_i128 (if a.position_size > 0 then ((A - c : Nat) : Int)
      else -((A - c : Nat) : Int))).toNat = A - c := by
    unfold saturating_abs_i128
    split
    · rename_i hp
      rw [if_neg (by simp only [I128_MIN]; omega)]; omega
    · rename_i hp
      rw [if_neg (by simp only [I128_MIN]; omega)]; omega
  simp only [hab]
  simpa using hm

/-- Helper: writing an `i128` index and a `u64` slot keeps the engine well formed. -/
theorem WF_funding_fields (M : Nat) (e : RiskEngine) (fi : Int) (s : Nat)
    (h : RiskEngine.WF M e) (hfi : InI 128 fi) (hs : InU 64 s) :
    RiskEngine.WF M { e with funding_index_qpb_e6 := fi, last_funding_slot := s } := by
  unfold RiskEngine.WF at *
  obtain ⟨h1, h2, h3, h4, _, _, h7⟩ := h
  exact ⟨h1, h2, h3, h4, hfi, hs, h7⟩

/-- Helper: writing an `i64` rate keeps the engine well formed. -/
theorem WF_rate_field (M : Nat) (e : RiskEngine) (r : Int)
    (h : RiskEngine.WF M e) (hr : InI 64 r) :
    RiskEngine.WF M { e with funding_rate_bps_per_slot_last := r } := by
  unfold RiskEngine.WF at *
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, hr, h8⟩

/-- `accrue_funding` preserves `RiskEngine.WF`: the index it writes is checked to fit `i128`.
    Precondition: `now_slot` is a `u64` (its Rust type). -/
theorem accrue_funding_WF (M : Nat) (e e' : RiskEngine) (now o : Nat)
    (hwf : RiskEngine.WF M e) (hnow : InU 64 now)
    (h : accrue_funding e now o = .ok e') : RiskEngine.WF M e' := by
  have hfi : InI 128 e.funding_index_qpb_e6 := hwf.2.2.2.2.1
  unfold accrue_funding at h
  simp only at h
  by_cases h1 : now < e.last_funding_slot
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : u64_sat_sub now e.last_funding_slot = 0
    · simp only [h2, ↓reduceIte] at h; cases h; exact hwf
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : o = 0 ∨ o > MAX_ORACLE_PRICE
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h
        cases hv : validate_funding_rate e e.funding_rate_bps_per_slot_last with
        | error => simp only [hv] at h; cases h
        | ok u =>
          cases u
          simp only [hv] at h
          by_cases h4 : u64_sat_sub now e.last_funding_slot > FUNDING_MAX_DT
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : e.funding_rate_bps_per_slot_last = 0
            · rw [if_pos h5] at h; cases h
              exact WF_funding_fields M e _ now hwf hfi hnow
            · simp only [h5, ↓reduceIte] at h; cases h
          · simp only [h4, ↓reduceIte] at h
            generalize funding_delta (↑o) e.funding_rate_bps_per_slot_last ↑(u64_sat_sub now e.last_funding_slot) = od at h
            cases od with
            | none => simp only at h; cases h
            | some delta =>
              simp only at h
              cases ha : i128_checked_add e.funding_index_qpb_e6 delta with
              | none => simp only [ha] at h; cases h
              | some fi =>
                simp only [ha] at h; cases h
                have := (chkI_some' ha)
                exact WF_funding_fields M e fi now hwf this hnow
where
  chkI_some' {a b r : Int} (h : i128_checked_add a b = some r) : InI 128 r := by
    unfold i128_checked_add chkI at h; split at h <;> simp_all [InI]

/-- `set_funding_rate_for_next_interval` preserves `RiskEngine.WF`. Precondition: the rate is
    an `i64` (its Rust type). -/
theorem set_funding_rate_WF (M : Nat) (e e' : RiskEngine) (r : Int)
    (hwf : RiskEngine.WF M e) (hr : InI 64 r)
    (h : set_funding_rate_for_next_interval e r = .ok e') : RiskEngine.WF M e' := by
  unfold set_funding_rate_for_next_interval at h
  cases hv : validate_funding_rate e r with
  | error => simp only [hv] at h; cases h
  | ok u => cases u; simp only [hv] at h; cases h; exact WF_rate_field M e r hwf hr

/-- Helper: writing a well-formed account keeps the engine well formed. -/
theorem setAcct_WF (M : Nat) (e : RiskEngine) (idx : Nat) (a : Account)
    (h : RiskEngine.WF M e) (ha : a.WF) : RiskEngine.WF M (setAcct e idx a) := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, by simp [setAcct, a32], ?_⟩
  intro x hx
  rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | hx
  · exact a33 x hx
  · exact hx ▸ ha

/-- Helper: every slot of a well-formed engine holds a well-formed account. -/
theorem KeeperLocal.acct_WF (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) : (acct e idx).WF := by
  have : acct e idx = e.accounts[idx] := by simp [acct, Array.getD_eq_getD_getElem?, hi]
  rw [this]
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (Array.getElem_mem hi)

/-- Helper: a saturated value fits its width. -/
theorem satU_lt (w : Nat) (x : Int) : satU w x < 2 ^ w := by
  unfold satU
  have : 0 < 2 ^ w := Nat.two_pow_pos w
  split
  · omega
  · split <;> omega

/-- Helper: `set_pnl` with an `i128` value keeps the engine well formed. -/
theorem KeeperLocal.set_pnl_WF (M : Nat) (e : RiskEngine) (idx : Nat) (p : Int)
    (h : RiskEngine.WF M e) (hi : idx < e.accounts.size) (hp : InI 128 p) :
    RiskEngine.WF M (set_pnl e idx p) := by
  unfold set_pnl
  apply setAcct_WF
  · unfold RiskEngine.WF at *
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, satU_lt 128 _, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩
  · have ha := acct_WF M e idx h hi
    unfold Account.WF at *
    obtain ⟨b1, b2, b3, _, b5⟩ := ha
    exact ⟨b1, b2, b3, hp, b5⟩

/-- Helper: a used slot is below `MAX_ACCOUNTS`. -/
theorem KeeperLocal.is_used_lt {M : Nat} {e : RiskEngine} {idx : Nat} (h : is_used M e idx = true) : idx < M := by
  unfold is_used at h; split at h
  · simp at h
  · omega

/-- `touch_account` preserves `RiskEngine.WF`: the new PnL is a checked `i128` subtraction and
    the aggregate `pnl_pos_tot` saturates within `u128`. No precondition. -/
theorem touch_account_WF (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (hwf : RiskEngine.WF M e) (h : touch_account M e idx = .ok e') : RiskEngine.WF M e' := by
  have hsz : e.accounts.size = M := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfi : InI 128 e.funding_index_qpb_e6 := hwf.2.2.2.2.1
  unfold touch_account at h
  split at h
  · cases h
  · rename_i hu
    have hi : idx < e.accounts.size := by
      rw [hsz]; exact is_used_lt (by simpa using hu)
    unfold settle_account_funding at h
    simp only at h
    cases hs : i128_checked_sub e.funding_index_qpb_e6 (acct e idx).funding_index with
    | none => simp only [hs] at h; cases h
    | some delta_f =>
      simp only [hs] at h
      have finish : ∀ e0 : RiskEngine, RiskEngine.WF M e0 → idx < e0.accounts.size →
          RiskEngine.WF M (setAcct e0 idx { acct e0 idx with funding_index := e.funding_index_qpb_e6 }) := by
        intro e0 h0 hi0
        apply setAcct_WF M e0 idx _ h0
        have ha := acct_WF M e0 idx h0 hi0
        unfold Account.WF at *
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, _, b11⟩ := ha
        exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, hfi, b11⟩
      by_cases hc : delta_f ≠ 0 ∧ (acct e idx).position_size ≠ 0
      · rw [if_pos hc] at h
        cases hp : funding_payment (acct e idx).position_size delta_f with
        | none => simp only [hp] at h; cases h
        | some payment =>
          cases hq : i128_checked_sub (acct e idx).pnl payment with
          | none => simp only [hp, hq] at h; cases h
          | some new_pnl =>
            simp only [hp, hq] at h; cases h
            have hin : InI 128 new_pnl := by
              unfold i128_checked_sub chkI at hq; split at hq <;> simp_all [InI]
            apply finish _ (set_pnl_WF M e idx new_pnl hwf hi hin)
            simp [set_pnl, setAcct, hi]
      · rw [if_neg hc] at h
        simp only at h; cases h
        exact finish e hwf hi

/-- The three balances conservation is about. -/
def money (e : RiskEngine) : Nat × Nat × InsuranceFund := (e.vault, e.c_tot, e.insurance_fund)

/-- Helper. -/
theorem money_setAcct (e : RiskEngine) (idx : Nat) (a : Account) : money (setAcct e idx a) = money e := rfl
/-- Helper. -/
theorem money_set_pnl (e : RiskEngine) (idx : Nat) (p : Int) : money (set_pnl e idx p) = money e := rfl

/-- Funding settlement moves PnL only: the vault, total capital and insurance are unchanged, so
    `c_tot + insurance ≤ vault` is preserved. No precondition. -/
theorem touch_account_money (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : touch_account M e idx = .ok e') : money e' = money e := by
  unfold touch_account at h
  split at h
  · cases h
  · unfold settle_account_funding at h
    simp only at h
    cases hs : i128_checked_sub e.funding_index_qpb_e6 (acct e idx).funding_index with
    | none => simp only [hs] at h; cases h
    | some delta_f =>
      simp only [hs] at h
      by_cases hc : delta_f ≠ 0 ∧ (acct e idx).position_size ≠ 0
      · rw [if_pos hc] at h
        cases hp : funding_payment (acct e idx).position_size delta_f with
        | none => simp only [hp] at h; cases h
        | some payment =>
          cases hq : i128_checked_sub (acct e idx).pnl payment with
          | none => simp only [hp, hq] at h; cases h
          | some new_pnl => simp only [hp, hq] at h; cases h; rfl
      · rw [if_neg hc] at h
        simp only at h; cases h; rfl

/-- Accruing the global funding index moves no money. No precondition. -/
theorem accrue_funding_money (e e' : RiskEngine) (now o : Nat)
    (h : accrue_funding e now o = .ok e') : money e' = money e := by
  unfold accrue_funding at h
  simp only at h
  repeat' (first | (split at h) | (cases h; rfl) | (cases h))

/-- Mark-to-oracle settlement moves PnL only (vault, total capital, insurance unchanged).
    No precondition. -/
theorem settle_mark_to_oracle_money (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle M e idx o = .ok e') : money e' = money e := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

/-- Restarting warmup moves no money. No precondition. -/
theorem update_warmup_slope_money (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : update_warmup_slope M e idx = .ok e') : money e' = money e := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; rfl

/-- `P` holds of every value `m` returns with `Ok` (from any state). -/
def OkPost {α : Type} (m : EngM α) (P : α → Prop) : Prop :=
  ∀ e a e', m.exec e = (.ok a, e') → P a

/-- Helper: running `pure`. -/
theorem exec_pure {α : Type} (a : α) (e : RiskEngine) : (pure a : EngM α).exec e = (.ok a, e) := rfl

/-- Helper: running a bind. -/
theorem exec_bind {α β : Type} (m : EngM α) (f : α → EngM β) (e : RiskEngine) :
    (m >>= f).exec e =
      match m.exec e with
      | (.ok a, s) => (f a).exec s
      | (.error x, s) => (.error x, s) := by
  simp only [EngM.exec, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, ExceptT.run, StateT.bind,
    StateT.run]
  cases (m e) with
  | mk r s => cases r <;> rfl

/-- Helper. -/
theorem OkPost_pure {α : Type} (a : α) (P : α → Prop) (h : P a) : OkPost (pure a) P := by
  intro e b e' hx
  rw [exec_pure] at hx
  cases hx; exact h

/-- Helper: a postcondition of the continuation holds for the bind, whatever the first step does. -/
theorem OkPost_bind {α β : Type} (m : EngM α) (f : α → EngM β) (P : β → Prop)
    (h : ∀ a, OkPost (f a) P) : OkPost (m >>= f) P := by
  intro e b e' hx
  rw [exec_bind] at hx
  generalize m.exec e = r at hx
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => exact h a s b e' hx
  | error x => cases hx

/-- Helper. -/
theorem OkPost_mono {α : Type} (m : EngM α) (P Q : α → Prop) (h : OkPost m P) (hPQ : ∀ a, P a → Q a) :
    OkPost m Q := fun e a e' hx => hPQ a (h e a e' hx)

/-- Helper: `x & (MAX_ACCOUNTS − 1)` is a slot index. -/
theorem mask_lt (x M : Nat) (hM : 0 < M) : x &&& ACCOUNT_IDX_MASK M < M := by
  have := @Nat.and_le_right x (M - 1)
  unfold ACCOUNT_IDX_MASK; omega

/-- The crank's cursor never leaves the slab: after the scanning loop of `keeper_crank` the
    index (written to `crank_cursor`, `colada.rs:1879`) is either the starting cursor (no slot
    scanned) or `< MAX_ACCOUNTS`, because every step masks it with `MAX_ACCOUNTS − 1`.
    Precondition: `MAX_ACCOUNTS > 0` (it is 4, 64 or 4096). -/
theorem crank_loop_idx (M now o : Nat) (fra : Bool) (hM : 0 < M) (fuel : Nat) :
    ∀ s, OkPost (crank_loop M now o fra fuel s) (fun r => r.idx = s.idx ∨ r.idx < M) := by
  induction fuel with
  | zero => intro s; exact OkPost_pure _ _ (Or.inl rfl)
  | succ fuel ih =>
    intro s
    simp only [crank_loop]
    split
    · exact OkPost_pure _ _ (Or.inl rfl)
    · apply OkPost_bind; intro w
      have hrec : ∀ s2 : CrankLoop, s2.idx < M →
          OkPost (crank_loop M now o fra fuel s2) (fun r => r.idx = s.idx ∨ r.idx < M) := by
        intro s2 h2
        exact OkPost_mono _ _ _ (ih s2) (fun r hr => Or.inr (by rcases hr with h | h
                                                                · rw [h]; exact h2
                                                                · exact h))
      split
      · apply OkPost_bind; intro x
        apply OkPost_bind; intro g
        split
        · exact OkPost_pure _ _ (Or.inr (mask_lt _ _ hM))
        · exact hrec _ (mask_lt _ _ hM)
      · apply OkPost_bind; intro g
        split
        · exact OkPost_pure _ _ (Or.inr (mask_lt _ _ hM))
        · exact hrec _ (mask_lt _ _ hM)

/-- Helper. -/
theorem chkI_some2 {w : Nat} {x r : Int} (h : chkI w x = some r) : r = x := by
  unfold chkI at h; split at h <;> simp_all

/-- Helper: a successful index increment is `trunc(p·r·dt / 10^4)`. -/
theorem funding_delta_some {p r dt D : Int} (h : funding_delta p r dt = some D) :
    D = (p * r * dt).tdiv 10000 := by
  unfold funding_delta at h
  simp only [bind, Option.bind] at h
  cases h1 : i128_checked_mul p r with
  | none => simp [h1] at h
  | some a =>
    simp only [h1] at h
    cases h2 : i128_checked_mul a dt with
    | none => simp [h2] at h
    | some b =>
      simp only [h2] at h
      have ha := chkI_some2 h1; have hb := chkI_some2 h2
      unfold i128_checked_div at h
      simp at h
      have := chkI_some2 h
      rw [this, hb, ha]

/-- Helper. -/
theorem tdiv_e4_nonneg (v : Int) (h : 0 ≤ v) : v.tdiv 10000 = v / 10000 := by
  rw [Int.tdiv_eq_ediv]; simp [h]

/-- Helper. -/
theorem tdiv_e4_nonpos (v : Int) (h : v ≤ 0) : v.tdiv 10000 = -((-v) / 10000) := by
  have := Int.neg_tdiv (-v) 10000
  rw [Int.neg_neg] at this
  rw [this, tdiv_e4_nonneg _ (by omega)]

/-- How much the funding index depends on the crank cadence: accruing `a + b` slots at once or
    in two steps (same price and rate) differs by at most one index unit, and the split version is
    never larger in magnitude — more frequent cranks charge at most one unit less per extra
    accrual, never more. No precondition beyond `a, b ≥ 0` (slot counts). -/
theorem funding_split_drift (p r a b D A B : Int) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : funding_delta p r (a + b) = some D) (hA : funding_delta p r a = some A)
    (hB : funding_delta p r b = some B) :
    (0 ≤ p * r → A + B ≤ D ∧ D ≤ A + B + 1) ∧ (p * r < 0 → D ≤ A + B ∧ A + B - 1 ≤ D) := by
  rw [funding_delta_some hD, funding_delta_some hA, funding_delta_some hB]
  rw [Int.mul_add]
  constructor
  · intro hpr
    have h1 : 0 ≤ p * r * a := Int.mul_nonneg hpr ha
    have h2 : 0 ≤ p * r * b := Int.mul_nonneg hpr hb
    rw [tdiv_e4_nonneg (p * r * a + p * r * b) (by omega), tdiv_e4_nonneg (p * r * a) h1,
      tdiv_e4_nonneg (p * r * b) h2]
    omega
  · intro hpr
    have h1 : p * r * a ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) ha
    have h2 : p * r * b ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hb
    rw [tdiv_e4_nonpos (p * r * a + p * r * b) (by omega), tdiv_e4_nonpos (p * r * a) h1,
      tdiv_e4_nonpos (p * r * b) h2]
    omega

/-- When `|oracle × rate × elapsed| < 10^4`, a successful accrual leaves the funding index
    unchanged while moving `last_funding_slot` to `now`: the funding of that interval is lost for
    good (see Findings: low-priced markets cranked every slot accrue no funding). No
    precondition. -/
theorem accrue_funding_small_lost (e e' : RiskEngine) (now o : Nat)
    (hsmall : ((o : Int) * e.funding_rate_bps_per_slot_last * (u64_sat_sub now e.last_funding_slot : Nat)).natAbs < 10000)
    (h : accrue_funding e now o = .ok e') :
    e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧ e'.last_funding_slot = now := by
  refine ⟨?_, accrue_funding_sets_last_slot e e' now o h⟩
  unfold accrue_funding at h
  simp only at h
  by_cases h1 : now < e.last_funding_slot
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : u64_sat_sub now e.last_funding_slot = 0
    · simp only [h2, ↓reduceIte] at h; cases h; rfl
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : o = 0 ∨ o > MAX_ORACLE_PRICE
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h
        cases hv : validate_funding_rate e e.funding_rate_bps_per_slot_last with
        | error => simp only [hv] at h; cases h
        | ok u =>
          cases u
          simp only [hv] at h
          by_cases h4 : u64_sat_sub now e.last_funding_slot > FUNDING_MAX_DT
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : e.funding_rate_bps_per_slot_last = 0
            · rw [if_pos h5] at h; cases h; rfl
            · rw [if_neg h5] at h; cases h
          · simp only [h4, ↓reduceIte] at h
            cases hd : funding_delta (↑o) e.funding_rate_bps_per_slot_last ↑(u64_sat_sub now e.last_funding_slot) with
            | none => simp only [hd] at h; cases h
            | some delta =>
              simp only [hd] at h
              cases ha : i128_checked_add e.funding_index_qpb_e6 delta with
              | none => simp only [ha] at h; cases h
              | some fi =>
                simp only [ha] at h; cases h
                have hdz : delta = 0 := by
                  rw [funding_delta_some hd]
                  generalize (o : Int) * e.funding_rate_bps_per_slot_last * ((u64_sat_sub now e.last_funding_slot : Nat) : Int) = v at *
                  by_cases hv0 : 0 ≤ v
                  · rw [tdiv_e4_nonneg _ hv0]; omega
                  · rw [tdiv_e4_nonpos _ (by omega)]; omega
                have := chkI_some2 ha
                simp [this, hdz]

/-- `c_tot + insurance ≤ vault`. -/
def Cons (e : RiskEngine) : Prop := e.c_tot + e.insurance_fund.balance ≤ e.vault

/-- Helper: reading back the slot just written. -/
theorem KeeperLocal.acct_setAcct_ne (e : RiskEngine) (i j : Nat) (a : Account) (h : i < e.accounts.size) :
    acct (setAcct e i a) i = a := by
  simp [acct, setAcct, Array.getD_eq_getD_getElem?, h]

/-- Helper: `set_capital` moves `c_tot` by the change of capital (saturating) and nothing else of the money. -/
theorem set_capital_parts (e : RiskEngine) (idx c : Nat) (h : idx < e.accounts.size) :
    let e' := set_capital e idx c
    e'.vault = e.vault ∧ e'.insurance_fund = e.insurance_fund ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
    e'.accounts.size = e.accounts.size ∧ acct e' idx = { acct e idx with capital := c } ∧
    e'.c_tot = (if c ≥ (acct e idx).capital then u128_sat_add e.c_tot (c - (acct e idx).capital)
                else u128_sat_sub e.c_tot ((acct e idx).capital - c)) := by
  intro e'
  refine ⟨rfl, rfl, rfl, by simp [e', set_capital, setAcct], ?_, rfl⟩
  simp only [e', set_capital]
  exact acct_setAcct_ne _ _ idx _ (by simpa [setAcct] using h)

/-- Helper: `set_pnl` moves no money. -/
theorem set_pnl_parts (e : RiskEngine) (idx : Nat) (p : Int) (h : idx < e.accounts.size) :
    let e' := set_pnl e idx p
    e'.vault = e.vault ∧ e'.insurance_fund = e.insurance_fund ∧ e'.c_tot = e.c_tot ∧
    e'.accounts.size = e.accounts.size ∧ acct e' idx = { acct e idx with pnl := p } ∧
    e'.params = e.params ∧ e'.current_slot = e.current_slot := by
  intro e'
  refine ⟨rfl, rfl, rfl, by simp [e', set_pnl, setAcct], ?_, rfl, rfl⟩
  simp only [e', set_pnl]
  exact acct_setAcct_ne _ _ idx _ (by simpa [setAcct] using h)

/-- Helper: writing an account moves no money. -/
theorem setAcct_parts (e : RiskEngine) (idx : Nat) (a : Account) :
    let e' := setAcct e idx a
    e'.vault = e.vault ∧ e'.insurance_fund = e.insurance_fund ∧ e'.c_tot = e.c_tot ∧
    e'.accounts.size = e.accounts.size := by
  intro e'; exact ⟨rfl, rfl, rfl, by simp [e', setAcct]⟩

/-- Helper. -/
theorem sat_add_le (a b : Nat) : u128_sat_add a b ≤ a + b := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega

/-- Helper: a saturating sum below `2^128` is exact. -/
theorem sat_add_eq (a b : Nat) (h : a + b < 2 ^ 128) : u128_sat_add a b = a + b := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega

/-- Helper: a saturating difference of a `u128` is the truncated difference. -/
theorem sat_sub_eq (a b : Nat) (h : a < 2 ^ 128) : u128_sat_sub a b = a - b := by
  unfold u128_sat_sub satU; split <;> (try split) <;> omega

/-- Paying fee debt from capital moves money from capital to insurance: the vault is unchanged
    and `c_tot + insurance ≤ vault` is preserved. Preconditions: conservation before; the vault
    is a `u128`; the account's capital is part of `c_tot` (`c_tot` is the sum of capitals,
    `RiskEngine` invariant maintained by `set_capital`); `idx` is a slot of the slab. -/
theorem pay_fee_debt_cons (e : RiskEngine) (idx : Nat) (hc : Cons e) (hv : e.vault < 2 ^ 128)
    (hcap : (acct e idx).capital ≤ e.c_tot) (hi : idx < e.accounts.size) :
    Cons (pay_fee_debt_from_capital e idx) ∧ (pay_fee_debt_from_capital e idx).vault = e.vault := by
  unfold pay_fee_debt_from_capital
  simp only
  split
  · split
    · rename_i _ hpay
      generalize hp : min (neg_i128_to_u128 (acct e idx).fee_credits) (acct e idx).capital = pay at *
      have hpc : pay ≤ (acct e idx).capital := by rw [← hp]; exact Nat.min_le_right _ _
      unfold Cons at hc
      have hcl : (acct e idx).capital < 2 ^ 128 := by omega
      have hnew : u128_sat_sub (acct e idx).capital pay = (acct e idx).capital - pay := sat_sub_eq _ _ hcl
      rw [hnew]
      have ⟨v1, i1, _, _, _, c1⟩ := set_capital_parts e idx ((acct e idx).capital - pay) hi
      rw [if_neg (by omega), sat_sub_eq _ _ (by omega)] at c1
      generalize set_capital e idx ((acct e idx).capital - pay) = e1 at *
      unfold Cons
      simp only [setAcct]
      rw [c1, v1, i1]
      have := sat_add_le e.insurance_fund.balance pay
      generalize (acct e idx).capital = cap at *
      exact ⟨by omega, rfl⟩
    · exact ⟨hc, rfl⟩
  · exact ⟨hc, rfl⟩

/-- The loss half of `settle_warmup_to_capital` (§6.1), verbatim. -/
def warmLoss (e : RiskEngine) (idx : Nat) : RiskEngine :=
    let pnl := (acct e idx).pnl
    if pnl < 0 then
        let need := neg_i128_to_u128 pnl
        let capital := (acct e idx).capital
        let pay := min need capital
        let e := if pay > 0 then
            let e := set_capital e idx (capital - pay)
            set_pnl e idx (i128_sat_add pnl (u128_as_i128 pay))
          else e
        if (acct e idx).pnl < 0 then set_pnl e idx 0 else e
      else e

/-- The profit half of `settle_warmup_to_capital` (§6.2), verbatim. -/
def warmProfit (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
    let pnl := (acct e idx).pnl
    if pnl > 0 then
      let positive_pnl := pnl.toNat
      let reserved := (acct e idx).reserved_pnl
      let avail_gross := u128_sat_sub positive_pnl reserved
      let started_at := (acct e idx).warmup_started_at_slot
      let elapsed := u64_sat_sub e.current_slot started_at
      let slope := (acct e idx).warmup_slope_per_step
      let cap := warmup_cap_for e avail_gross slope elapsed
      let x := min avail_gross cap
      let e :=
        if x > 0 then
          let (h_num, h_den) := haircut_ratio e
          let y := if h_den = 0 then x else mul_u128 x h_num / h_den
          let e := set_pnl e idx (pnl - x)
          let e := set_capital e idx (add_u128 (acct e idx).capital y)
          pay_fee_debt_from_capital e idx
        else e
      let e := setAcct e idx { acct e idx with warmup_started_at_slot := e.current_slot }
      let new_pnl := (acct e idx).pnl
      let new_avail := if new_pnl > 0 then u128_sat_sub new_pnl.toNat (acct e idx).reserved_pnl
                       else 0
      let slope := if e.params.warmup_period_slots > 0 then new_avail / e.params.warmup_period_slots
                   else new_avail
      .ok (setAcct e idx { acct e idx with warmup_slope_per_step := slope })
    else .ok e

/-- Helper: `settle_warmup_to_capital` is the loss half followed by the profit half. -/
theorem settle_warmup_split (M : Nat) (e : RiskEngine) (idx : Nat) :
    settle_warmup_to_capital M e idx =
      if !is_used M e idx then .error .AccountNotFound else warmProfit (warmLoss e idx) idx := rfl

/-- Helper: the magnitude of a negative `i128`. -/
theorem neg_to_u128_le (p : Int) (hp : InI 128 p) (hn : p < 0) :
    neg_i128_to_u128 p = p.natAbs := by
  unfold neg_i128_to_u128 InI at *
  split
  · rename_i h; subst h; simp [I128_MAX, I128_MIN]
  · unfold i128_as_u128 wrapU; simp only [I128_MIN] at *; omega

/-- The loss half of warmup settlement only moves capital into the loss (vault unchanged,
    `c_tot` decreases, conservation kept); a negative PnL ends at most zero; a nonnegative PnL is
    left untouched. Preconditions as in `settle_warmup_cons`. -/
theorem warmLoss_spec (e : RiskEngine) (idx : Nat) (hc : Cons e) (hv : e.vault < 2 ^ 128)
    (hi : idx < e.accounts.size) (hp : InI 128 (acct e idx).pnl) :
    Cons (warmLoss e idx) ∧ (warmLoss e idx).vault = e.vault ∧
    (warmLoss e idx).c_tot ≤ e.c_tot ∧ (warmLoss e idx).accounts.size = e.accounts.size ∧
    ((acct e idx).pnl < 0 → (acct (warmLoss e idx) idx).pnl ≤ 0) ∧
    (¬ (acct e idx).pnl < 0 → warmLoss e idx = e) := by
  unfold warmLoss
  simp only
  split
  · rename_i hneg
    generalize hpay : min (neg_i128_to_u128 (acct e idx).pnl) (acct e idx).capital = pay
    have hpn : pay ≤ (acct e idx).pnl.natAbs := by
      rw [← hpay, ← neg_to_u128_le _ hp hneg]; exact Nat.min_le_left _ _
    have hpc : pay ≤ (acct e idx).capital := by rw [← hpay]; exact Nat.min_le_right _ _
    -- the state after the capital payment
    have step : ∃ e2 : RiskEngine, (if pay > 0 then set_pnl (set_capital e idx ((acct e idx).capital - pay)) idx
          (i128_sat_add (acct e idx).pnl (u128_as_i128 pay)) else e) = e2 ∧
        Cons e2 ∧ e2.vault = e.vault ∧ e2.c_tot ≤ e.c_tot ∧ e2.accounts.size = e.accounts.size ∧
        (acct e2 idx).pnl ≤ 0 := by
      split
      · rename_i hpos
        have ⟨v1, i1, _, s1, a1, c1⟩ := set_capital_parts e idx ((acct e idx).capital - pay) hi
        have ⟨v2, i2, c2, s2, a2, _⟩ := set_pnl_parts (set_capital e idx ((acct e idx).capital - pay)) idx
          (i128_sat_add (acct e idx).pnl (u128_as_i128 pay)) (by rw [s1]; exact hi)
        rw [if_neg (by omega)] at c1
        have hct : (set_capital e idx ((acct e idx).capital - pay)).c_tot ≤ e.c_tot := by
          rw [c1]; unfold u128_sat_sub satU; split <;> (try split) <;> omega
        have hpnl : i128_sat_add (acct e idx).pnl (u128_as_i128 pay) ≤ 0 := by
          unfold i128_sat_add satI u128_as_i128 wrapI wrapU
          unfold InI at hp
          simp only at *
          split <;> (try split) <;> (try split) <;> omega
        refine ⟨_, rfl, ?_, by rw [v2, v1], by rw [c2]; exact hct, by rw [s2, s1], ?_⟩
        · unfold Cons at *; rw [c2, v2, v1, i2, i1]; omega
        · rw [a2]; exact hpnl
      · exact ⟨e, rfl, hc, rfl, Nat.le_refl _, rfl, Int.le_of_lt hneg⟩
    obtain ⟨e2, he2, hc2, hv2, hct2, hs2, hpnl2⟩ := step
    rw [he2]
    split
    · have ⟨v3, i3, c3, s3, a3, _⟩ := set_pnl_parts e2 idx 0 (by rw [hs2]; exact hi)
      refine ⟨?_, by rw [v3, hv2], by rw [c3]; exact hct2, by rw [s3, hs2], fun _ => by rw [a3]; exact Int.le_refl 0, fun h => absurd hneg h⟩
      unfold Cons at *; rw [c3, v3, i3]; exact hc2
    · exact ⟨hc2, hv2, hct2, hs2, fun _ => hpnl2, fun h => absurd hneg h⟩
  · rename_i hnn
    exact ⟨hc, rfl, Nat.le_refl _, rfl, fun h => absurd h hnn, fun _ => rfl⟩

/-- Helper. -/
theorem Cons_setAcct (e : RiskEngine) (i : Nat) (a : Account) : Cons (setAcct e i a) = Cons e := rfl
/-- Helper. -/
theorem vault_setAcct (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).vault = e.vault := rfl

/-- Helper. -/
theorem sat_mul_le (a b : Nat) : u128_sat_mul a b ≤ a * b := by
  unfold u128_sat_mul satU; split <;> (try split) <;> omega

/-- Helper: under conservation the haircut is `min(vault − c_tot − insurance, pnl_pos_tot) / pnl_pos_tot`. -/
theorem haircut_eq (e : RiskEngine) (hc : Cons e) (hv : e.vault < 2 ^ 128) (hp : 0 < e.pnl_pos_tot) :
    haircut_ratio e = (min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot, e.pnl_pos_tot) := by
  unfold Cons at hc
  have hobl : u128_sat_add e.c_tot e.insurance_fund.balance = e.c_tot + e.insurance_fund.balance :=
    sat_add_eq _ _ (by omega)
  unfold haircut_ratio signed_residual
  rw [if_neg (by omega)]
  simp only [hobl, if_pos hc]
  rfl

/-- The haircut never converts more profit than the vault surplus: for any amount `x` up to
    the total positive PnL, `c_tot + insurance + x·h_num/h_den ≤ vault`. -/
theorem haircut_payout (e : RiskEngine) (hc : Cons e) (x : Nat)
    (hx : x ≤ e.pnl_pos_tot) (hp : 0 < e.pnl_pos_tot) :
    e.c_tot + e.insurance_fund.balance +
      mul_u128 x (min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot) / e.pnl_pos_tot
      ≤ e.vault := by
  unfold Cons at hc
  generalize hn : min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot = n
  have hnle : n ≤ e.vault - (e.c_tot + e.insurance_fund.balance) := by rw [← hn]; exact Nat.min_le_left _ _
  have hm : mul_u128 x n ≤ n * e.pnl_pos_tot :=
    Nat.le_trans (sat_mul_le x n) (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left n hx)
  have hy : mul_u128 x n / e.pnl_pos_tot ≤ n :=
    Nat.le_trans (Nat.div_le_div_right hm) (by rw [Nat.mul_div_cancel n hp]; exact Nat.le_refl _)
  omega

/-- The profit half of warmup settlement keeps conservation: the capital it creates is backed
    by the vault surplus. Preconditions as in `settle_warmup_cons`. -/
theorem warmProfit_cons (e e' : RiskEngine) (idx : Nat) (hc : Cons e) (hv : e.vault < 2 ^ 128)
    (hcap : (acct e idx).capital ≤ e.c_tot) (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot)
    (hi : idx < e.accounts.size) (h : warmProfit e idx = .ok e') :
    Cons e' ∧ e'.vault = e.vault := by
  unfold warmProfit at h
  by_cases hpos : (acct e idx).pnl > 0
  · rw [if_pos hpos] at h
    injection h with h
    subst h
    rw [Cons_setAcct, Cons_setAcct, vault_setAcct, vault_setAcct]
    unfold clamp_pos_i128 at hppt; rw [if_pos hpos] at hppt
    have hp0 : 0 < e.pnl_pos_tot := by omega
    have hXle : (min (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))) ≤ e.pnl_pos_tot := by
      have h1 := Nat.min_le_left (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))
      have h2 : u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl ≤ (acct e idx).pnl.toNat := by
        unfold u128_sat_sub satU; split <;> (try split) <;> omega
      omega
    generalize (min (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))) = X at hXle ⊢
    split
    · rw [haircut_eq e hc hv hp0]
      dsimp only
      rw [if_neg (Nat.pos_iff_ne_zero.mp hp0)]
      have hpay := haircut_payout e hc X hXle hp0
      generalize mul_u128 X (min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot) / e.pnl_pos_tot = y at hpay ⊢
      have ⟨v1, i1, c1, s1, a1, _, _⟩ := set_pnl_parts e idx ((acct e idx).pnl - X) hi
      generalize set_pnl e idx ((acct e idx).pnl - X) = e1 at v1 i1 c1 s1 a1 ⊢
      have hcap1 : (acct e1 idx).capital = (acct e idx).capital := by rw [a1]
      rw [hcap1]
      have ⟨v2, i2, _, s2, a2, c2⟩ := set_capital_parts e1 idx (add_u128 (acct e idx).capital y) (by rw [s1]; exact hi)
      rw [hcap1] at c2
      unfold Cons at hc
      have hs := sat_add_le (acct e idx).capital y
      have hge : add_u128 (acct e idx).capital y ≥ (acct e idx).capital := by
        unfold add_u128 u128_sat_add satU; split <;> (try split) <;> omega
      rw [if_pos hge] at c2
      have hct2 : (set_capital e1 idx (add_u128 (acct e idx).capital y)).c_tot =
          e.c_tot + (add_u128 (acct e idx).capital y - (acct e idx).capital) := by
        rw [c2, c1]; exact sat_add_eq _ _ (by unfold add_u128 at *; omega)
      generalize set_capital e1 idx (add_u128 (acct e idx).capital y) = e2 at v2 i2 s2 a2 hct2 ⊢
      have hc2 : Cons e2 := by unfold Cons add_u128 at *; rw [hct2, i2, i1, v2, v1]; omega
      have hcap2 : (acct e2 idx).capital ≤ e2.c_tot := by
        rw [a2, hct2]; show add_u128 (acct e idx).capital y ≤ _; omega
      have hpf := pay_fee_debt_cons e2 idx hc2 (by rw [v2, v1]; exact hv) hcap2 (by rw [s2, s1]; exact hi)
      exact ⟨hpf.1, by rw [hpf.2, v2, v1]⟩
    · exact ⟨hc, rfl⟩
  · rw [if_neg hpos] at h
    injection h with h
    subst h
    exact ⟨hc, rfl⟩

/-- Converting warmed-up profit into capital (and losses out of capital) never creates money:
    the vault is unchanged and `c_tot + insurance ≤ vault` still holds afterwards, because the
    profit is paid at the haircut, i.e. out of the vault surplus. Preconditions: conservation
    before; the vault is a `u128`; the account's capital is part of `c_tot` and its positive PnL
    part of `pnl_pos_tot` (the aggregates maintained by `set_capital`/`set_pnl`); `idx` is a slot
    of the slab; the PnL is an `i128` (`Account.WF`). -/
theorem settle_warmup_cons (M : Nat) (e e' : RiskEngine) (idx : Nat) (hc : Cons e) (hv : e.vault < 2 ^ 128)
    (hcap : (acct e idx).capital ≤ e.c_tot) (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot)
    (hi : idx < e.accounts.size) (hp : InI 128 (acct e idx).pnl)
    (h : settle_warmup_to_capital M e idx = .ok e') :
    Cons e' ∧ e'.vault = e.vault := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · have ⟨hcL, hvL, _, _, hneg, hnn⟩ := warmLoss_spec e idx hc hv hi hp
    by_cases hn : (acct e idx).pnl < 0
    · unfold warmProfit at h
      rw [if_neg (by have := hneg hn; omega)] at h
      injection h with h
      subst h
      exact ⟨hcL, hvL⟩
    · rw [hnn hn] at h
      exact warmProfit_cons e e' idx hc hv hcap hppt hi h

/-- The crank's step `(idx + 1) & (MAX_ACCOUNTS − 1)` (`colada.rs:1867`) is the cyclic successor
    `(idx + 1) mod MAX_ACCOUNTS`. Precondition: `MAX_ACCOUNTS` is a power of two ≤ 2^16 (the
    compile-time assertion at `colada.rs:40`). -/
theorem mask_succ (M : Nat) (hM : MaxAccountsOk M) (i : Nat) :
    (i + 1) &&& ACCOUNT_IDX_MASK M = (i + 1) % M := by
  obtain ⟨k, rfl, _⟩ := hM
  unfold ACCOUNT_IDX_MASK
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Helper. -/
theorem mod_small (r m M : Nat) (hr : r < M) (hm : m < M) :
    (r + m) % M = if r + m < M then r + m else r + m - M := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)

/-- Walking the slab cyclically from any start, each of the `MAX_ACCOUNTS` slots is reached at
    exactly one step among the first `MAX_ACCOUNTS`: a full sweep visits every slot, and so every
    account, exactly once. -/
theorem orbit_exactly_once (M start j : Nat) (hM : 0 < M) (hj : j < M) :
    ∃ n, n < M ∧ (start + n) % M = j ∧ ∀ m, m < M → (start + m) % M = j → m = n := by
  have hr : start % M < M := Nat.mod_lt _ hM
  have key : ∀ m, (start + m) % M = (start % M + m) % M := fun m => (Nat.mod_add_mod start M m).symm
  generalize start % M = r at hr key
  refine ⟨if r ≤ j then j - r else j + M - r, by split <;> omega, ?_, ?_⟩
  · rw [key, mod_small r _ M hr (by split <;> omega)]
    split <;> split <;> omega
  · intro m hm h
    rw [key, mod_small r m M hr hm] at h
    split at h <;> split <;> omega

/-- The scanning loop of `keeper_crank` moves the cursor by exactly one slot per iteration:
    after `n ≤ fuel` iterations it is at `(start + n) mod MAX_ACCOUNTS`, and the slots it
    scanned are `start, start + 1, …, start + n − 1` (mod `MAX_ACCOUNTS`). With the fuel
    `MAX_ACCOUNTS` used by `keeper_crank`, `orbit_exactly_once` makes these slots pairwise
    distinct: no account is processed twice in one crank, and consecutive cranks (the cursor is
    stored at `colada.rs:1879`) continue the same cyclic order, so a sweep visits each slot
    once. Preconditions: `MAX_ACCOUNTS` is a power of two ≤ 2^16 (`colada.rs:40`); the starting
    cursor is a slot (`crank_cursor` starts at 0 and is only written from this loop,
    `crank_loop_idx`). -/
theorem crank_loop_orbit (M now o : Nat) (fra : Bool) (hM : MaxAccountsOk M) (fuel : Nat) :
    ∀ s : CrankLoop, s.idx < M →
      OkPost (crank_loop M now o fra fuel s) (fun r => ∃ n, n ≤ fuel ∧ r.idx = (s.idx + n) % M) := by
  induction fuel with
  | zero => intro s hs; exact OkPost_pure _ _ ⟨0, Nat.le_refl _, (Nat.mod_eq_of_lt hs).symm⟩
  | succ fuel ih =>
    intro s hs
    have hpos : 0 < M := by obtain ⟨k, rfl, _⟩ := hM; exact Nat.two_pow_pos k
    have hrec : ∀ s2 : CrankLoop, s2.idx = (s.idx + 1) % M →
        OkPost (crank_loop M now o fra fuel s2) (fun r => ∃ n, n ≤ fuel + 1 ∧ r.idx = (s.idx + n) % M) := by
      intro s2 h2
      refine OkPost_mono _ _ _ (ih s2 (by rw [h2]; exact Nat.mod_lt _ hpos)) (fun r ⟨n, hn, hr⟩ => ⟨n + 1, by omega, ?_⟩)
      rw [hr, h2, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 n]
    have h1 : (s.idx + 1) &&& ACCOUNT_IDX_MASK M = (s.idx + 1) % M := mask_succ M hM s.idx
    simp only [crank_loop]
    split
    · exact OkPost_pure _ _ ⟨0, Nat.zero_le _, (Nat.mod_eq_of_lt hs).symm⟩
    · apply OkPost_bind; intro w
      split
      · apply OkPost_bind; intro x
        apply OkPost_bind; intro g
        split
        · exact OkPost_pure _ _ ⟨1, by omega, h1⟩
        · exact hrec _ h1
      · apply OkPost_bind; intro g
        split
        · exact OkPost_pure _ _ ⟨1, by omega, h1⟩
        · exact hrec _ h1

/-- Helper. -/
theorem exec_get (e : RiskEngine) : (get : EngM RiskEngine).exec e = (.ok e, e) := rfl
/-- Helper. -/
theorem exec_set (e e' : RiskEngine) : (set e' : EngM PUnit).exec e = (.ok (), e') := rfl

/-- Helper: `charge_liquidation_fee_delta` in closed form (panic when the fee formula overflows;
    no write when nothing is due or the account has no capital). -/
theorem charge_fee_exec (idx t o paid : Nat) (e : RiskEngine) :
    (charge_liquidation_fee_delta idx t o paid).exec e =
      match liquidation_fee_for_abs e t o with
      | none => (.error .panic, e)
      | some raw =>
        if u128_sat_sub (min raw e.params.liquidation_fee_cap) paid = 0 then (.ok paid, e)
        else if min (u128_sat_sub (min raw e.params.liquidation_fee_cap) paid) (acct e idx).capital = 0 then (.ok paid, e)
        else
          let pay := min (u128_sat_sub (min raw e.params.liquidation_fee_cap) paid) (acct e idx).capital
          let e1 := set_capital e idx (u128_sat_sub (acct e idx).capital pay)
          (.ok (u128_sat_add paid pay), { e1 with insurance_fund :=
            { balance := u128_sat_add e1.insurance_fund.balance pay,
              fee_revenue := u128_sat_add e1.insurance_fund.fee_revenue pay } }) := by
  rw [charge_liquidation_fee_delta, exec_bind, exec_get]
  dsimp only
  rw [exec_bind]
  cases hf : liquidation_fee_for_abs e t o with
  | none => rfl
  | some raw =>
    rw [strict, exec_pure]
    dsimp only
    split
    · rfl
    · split
      · rfl
      · rw [exec_bind, exec_set]; rfl

/-- Helper: a computed liquidation fee fits `u128`. -/
theorem liq_fee_lt (e : RiskEngine) (t o raw : Nat) (h : liquidation_fee_for_abs e t o = some raw) :
    raw < 2 ^ 128 := by
  unfold liquidation_fee_for_abs at h
  dsimp only at h
  split at h
  · cases hc : u128_add_strict (mul_u128 (mul_u128 t o / 1000000) e.params.liquidation_fee_bps) 9999 with
    | none => rw [hc] at h; cases h
    | some v =>
      rw [hc] at h
      simp only [Option.map] at h
      cases h
      unfold u128_add_strict u128_checked_add chkU at hc
      split at hc
      · cases hc; omega
      · cases hc
  · cases h; exact Nat.two_pow_pos 128

/-- The liquidation fee moves money from the account's capital to insurance and nothing else:
    the vault is unchanged, conservation holds afterwards, the capital falls by exactly the
    increment `r − paid` that insurance receives, and the total charged over the liquidation
    never exceeds `liquidation_fee_cap` (or the amount already paid). Preconditions:
    conservation before; the vault is a `u128`; the account's capital is part of `c_tot`; `idx`
    is a slot of the slab. -/
theorem charge_liq_fee_cons (idx t o paid r : Nat) (e e' : RiskEngine) (hc : Cons e)
    (hv : e.vault < 2 ^ 128) (hcap : (acct e idx).capital ≤ e.c_tot) (hi : idx < e.accounts.size)
    (h : (charge_liquidation_fee_delta idx t o paid).exec e = (.ok r, e')) :
    Cons e' ∧ e'.vault = e.vault ∧ paid ≤ r ∧
    (acct e' idx).capital + (r - paid) = (acct e idx).capital ∧
    e'.insurance_fund.balance = e.insurance_fund.balance + (r - paid) ∧
    r ≤ max paid e.params.liquidation_fee_cap := by
  rw [charge_fee_exec] at h
  cases hf : liquidation_fee_for_abs e t o with
  | none => rw [hf] at h; cases h
  | some raw =>
    rw [hf] at h
    have hraw := liq_fee_lt e t o raw hf
    dsimp only at h
    split at h
    · cases h; exact ⟨hc, rfl, Nat.le_refl _, by omega, by omega, Nat.le_max_left _ _⟩
    · rename_i hd
      split at h
      · cases h; exact ⟨hc, rfl, Nat.le_refl _, by omega, by omega, Nat.le_max_left _ _⟩
      · rename_i hp
        cases h
        generalize hT : min raw e.params.liquidation_fee_cap = T at hd hp
        have hT1 : T ≤ raw := by rw [← hT]; exact Nat.min_le_left _ _
        have hT2 : T ≤ e.params.liquidation_fee_cap := by rw [← hT]; exact Nat.min_le_right _ _
        have hdl : u128_sat_sub T paid = T - paid := sat_sub_eq _ _ (by omega)
        rw [hdl] at hd hp ⊢
        generalize hP : min (T - paid) (acct e idx).capital = pay at hp ⊢
        have hP1 : pay ≤ T - paid := by rw [← hP]; exact Nat.min_le_left _ _
        have hP2 : pay ≤ (acct e idx).capital := by rw [← hP]; exact Nat.min_le_right _ _
        unfold Cons at hc
        have hcl : u128_sat_sub (acct e idx).capital pay = (acct e idx).capital - pay := sat_sub_eq _ _ (by omega)
        rw [hcl]
        have ⟨v1, i1, _, _, a1, c1⟩ := set_capital_parts e idx ((acct e idx).capital - pay) hi
        rw [if_neg (by omega)] at c1
        have hc1 : u128_sat_sub e.c_tot ((acct e idx).capital - ((acct e idx).capital - pay)) = e.c_tot - pay := by
          rw [sat_sub_eq _ _ (by omega)]; omega
        rw [hc1] at c1
        generalize set_capital e idx ((acct e idx).capital - pay) = e1 at v1 i1 a1 c1
        have hr : u128_sat_add paid pay = paid + pay := sat_add_eq _ _ (by omega)
        have hi2 : u128_sat_add e1.insurance_fund.balance pay = e.insurance_fund.balance + pay := by
          rw [i1]; exact sat_add_eq _ _ (by omega)
        rw [hr]
        refine ⟨?_, v1, by omega, ?_, ?_, ?_⟩
        · show e1.c_tot + u128_sat_add e1.insurance_fund.balance pay ≤ e1.vault
          rw [hi2, c1, v1]; omega
        · show (acct e1 idx).capital + (paid + pay - paid) = _
          rw [a1]; show (acct e idx).capital - pay + (paid + pay - paid) = _; omega
        · show u128_sat_add e1.insurance_fund.balance pay = _
          rw [hi2]; omega
        · omega

/-- `Q` holds on the state an engine method leaves, whatever its outcome (`Ok`, `Err` after
    partial writes — kept by swallowing callers — or panic). -/
def AllPost {α : Type} (m : EngM α) (e : RiskEngine) (Q : RiskEngine → Prop) : Prop :=
  ∀ r e', m.exec e = (r, e') → Q e'

/-- Helper. -/
theorem AllPost_pure {α : Type} (a : α) (e : RiskEngine) (Q : RiskEngine → Prop) (h : Q e) :
    AllPost (pure a) e Q := by
  intro r e' hx; rw [exec_pure] at hx; cases hx; exact h

/-- Helper: `AllPost` through a bind (the first step's failure state must satisfy `Q`). -/
theorem AllPost_bind {α β : Type} (m : EngM α) (f : α → EngM β) (e : RiskEngine) (Q : RiskEngine → Prop)
    (hm : AllPost m e Q) (hf : ∀ a e1, m.exec e = (.ok a, e1) → AllPost (f a) e1 Q) :
    AllPost (m >>= f) e Q := by
  intro r e' hx
  rw [exec_bind] at hx
  cases h1 : m.exec e with
  | mk r1 e1 =>
    rw [h1] at hx
    cases r1 with
    | ok a => exact hf a e1 h1 r e' hx
    | error x => cases hx; exact hm _ _ h1

/-- Helper. -/
theorem AllPost_get_bind {β : Type} (f : RiskEngine → EngM β) (e : RiskEngine) (Q : RiskEngine → Prop)
    (h : AllPost (f e) e Q) : AllPost (get >>= f) e Q := by
  intro r e' hx; rw [exec_bind, exec_get] at hx; exact h r e' hx

/-- Helper. -/
theorem AllPost_set_bind {β : Type} (x : RiskEngine) (f : PUnit → EngM β) (e : RiskEngine) (Q : RiskEngine → Prop)
    (hx : Q x) (h : AllPost (f ()) x Q) : AllPost (set x >>= f) e Q := by
  intro r e' hy; rw [exec_bind, exec_set] at hy; exact h r e' hy

/-- Helper. -/
theorem AllPost_set (x : RiskEngine) (e : RiskEngine) (Q : RiskEngine → Prop)
    (hx : Q x) : AllPost (set x : EngM PUnit) e Q := by
  intro r e' hy; rw [exec_set] at hy; cases hy; exact hx

/-- Helper. -/
theorem AllPost_someOr_bind {α β : Type} (o : Option α) (err : RiskError) (f : α → EngM β) (e : RiskEngine)
    (Q : RiskEngine → Prop) (he : Q e) (h : ∀ a, o = some a → AllPost (f a) e Q) :
    AllPost (someOr o err >>= f) e Q := by
  cases ho : o with
  | none => intro r e' hy; rw [exec_bind] at hy; cases hy; exact he
  | some a => intro r e' hy; rw [exec_bind] at hy; exact h a ho r e' hy

/-- Helper. -/
theorem AllPost_liftStep_bind {β : Type} (g : RiskEngine → Result RiskEngine) (f : Unit → EngM β) (e : RiskEngine)
    (Q : RiskEngine → Prop) (he : Q e) (h : ∀ e1, g e = .ok e1 → AllPost (f ()) e1 Q) :
    AllPost (liftStep g >>= f) e Q := by
  intro r e' hy
  rw [exec_bind] at hy
  unfold liftStep at hy
  rw [exec_bind, exec_get] at hy
  dsimp only at hy
  cases hg : g e with
  | ok e1 => rw [hg] at hy; exact h e1 hg r e' hy
  | error x => rw [hg] at hy; cases hy; exact he

/-- The tail of `oracle_close_position_core` (`colada.rs:2227–2239`), verbatim. -/
def closeTail (M idx abs_pos : Nat) (mark_pnl : Int) (cap_before : Nat) : EngM ClosedOutcome := do
  liftStep (fun e => settle_warmup_to_capital M e idx)
  let e ← get
  if (acct e idx).pnl < 0 then set (set_pnl e idx 0)
  let e ← get
  return { abs_pos := abs_pos, mark_pnl := mark_pnl, cap_before := cap_before,
           cap_after := (acct e idx).capital, position_was_closed := true }

/-- The writes of `oracle_close_position_core` after the mark (`colada.rs:2196–2239`), verbatim. -/
def closeRest (M idx o : Nat) (e : RiskEngine) (pos : Int) (abs_pos cap_before : Nat) (mark_pnl : Int) :
    EngM ClosedOutcome := do
  let new_pnl := i128_sat_add (acct e idx).pnl mark_pnl
  let e := set_pnl e idx new_pnl
  let e := setAcct e idx { acct e idx with position_size := 0, entry_price := o }
  set e
  let oi ← someOr (u128_checked_sub e.total_open_interest abs_pos) .Overflow
  let e := { e with total_open_interest := oi }
  set e
  if (acct e idx).is_lp then
    let n ← someOr (i128_checked_sub e.net_lp_pos pos) .Overflow
    set { e with net_lp_pos := n }
    let e ← get
    let s ← someOr (u128_checked_sub e.lp_sum_abs abs_pos) .Overflow
    set { e with lp_sum_abs := s }
  closeTail M idx abs_pos mark_pnl cap_before

/-- Helper: `oracle_close_position_core` is the read and mark followed by `closeRest` (by `rfl`). -/
theorem close_core_split (M idx o : Nat) :
    oracle_close_position_core M idx o = (do
      let e ← get
      if (acct e idx).position_size = 0 then return ClosedOutcome.noClose (acct e idx).capital
      closeRest M idx o e (acct e idx).position_size (saturating_abs_i128 (acct e idx).position_size).toNat
        (acct e idx).capital
        (match mark_pnl_for_position (acct e idx).position_size (acct e idx).entry_price o with
          | .ok p => p
          | .error _ => -u128_to_i128_clamped (acct e idx).capital)) := rfl

/-- Helper: the warmup settlement and negative-PnL write-off at the end of a close keep
    conservation in every outcome. -/
theorem closeTail_cons (M idx abs : Nat) (mk : Int) (cap V : Nat) (E : RiskEngine) (hc : Cons E)
    (hV : E.vault = V) (hv : V < 2 ^ 128) (hcap : (acct E idx).capital ≤ E.c_tot)
    (hppt : clamp_pos_i128 (acct E idx).pnl ≤ E.pnl_pos_tot) (hi : idx < E.accounts.size)
    (hp : InI 128 (acct E idx).pnl) :
    AllPost (closeTail M idx abs mk cap) E (fun e' => Cons e' ∧ e'.vault = V) := by
  unfold closeTail
  refine AllPost_liftStep_bind _ _ _ _ ⟨hc, hV⟩ ?_
  intro e1 h1
  have ⟨hc1, hv1⟩ := settle_warmup_cons M E e1 idx hc (hV ▸ hv) hcap hppt hi hp h1
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  split
  · refine AllPost_set_bind _ _ _ _ ⟨hc1, hv1.trans hV⟩ ?_
    refine AllPost_get_bind _ _ _ ?_
    exact AllPost_pure _ _ _ ⟨hc1, hv1.trans hV⟩
  · refine AllPost_get_bind _ _ _ ?_
    exact AllPost_pure _ _ _ ⟨hc1, hv1.trans hV⟩

/-- Helper: a saturated `i128` fits `i128`. -/
theorem satI_inI (x : Int) : InI 128 (satI 128 x) := by
  unfold satI InI; split <;> (try split) <;> omega

/-- Helper: after `set_pnl`, the account's positive PnL is still part of `pnl_pos_tot`. -/
theorem set_pnl_clamp (e : RiskEngine) (idx : Nat) (P : Int) (hP : InI 128 P) (hp : InI 128 (acct e idx).pnl)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) (hlt : e.pnl_pos_tot < 2 ^ 128) :
    clamp_pos_i128 P ≤ (set_pnl e idx P).pnl_pos_tot := by
  show clamp_pos_i128 P ≤ u128_sat_sub (u128_sat_add e.pnl_pos_tot (if P > 0 then P.toNat else 0))
    (if (acct e idx).pnl > 0 then (acct e idx).pnl.toNat else 0)
  unfold clamp_pos_i128 at hppt ⊢
  unfold InI at hP hp
  have ho : (if (acct e idx).pnl > 0 then (acct e idx).pnl.toNat else 0) < 2 ^ 127 := by split <;> omega
  have hn : (if P > 0 then P.toNat else 0) < 2 ^ 127 := by split <;> omega
  generalize (if (acct e idx).pnl > 0 then (acct e idx).pnl.toNat else 0) = a at ho hppt ⊢
  generalize (if P > 0 then P.toNat else 0) = b at hn ⊢
  unfold u128_sat_sub u128_sat_add satU
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Helper: the writes of a close after the mark keep conservation in every outcome. -/
theorem closeRest_cons (M idx o : Nat) (e : RiskEngine) (pos : Int) (abs cap : Nat) (mk : Int)
    (hc : Cons e) (hv : e.vault < 2 ^ 128) (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) (hlt : e.pnl_pos_tot < 2 ^ 128)
    (hi : idx < e.accounts.size) (hp : InI 128 (acct e idx).pnl) :
    AllPost (closeRest M idx o e pos abs cap mk) e (fun e' => Cons e' ∧ e'.vault = e.vault) := by
  unfold closeRest
  generalize hP : i128_sat_add (acct e idx).pnl mk = P
  have hPin : InI 128 P := by rw [← hP]; exact satI_inI _
  have ⟨v1, _, c1, s1, a1, _, _⟩ := set_pnl_parts e idx P hi
  have hcl := set_pnl_clamp e idx P hPin hp hppt hlt
  have hi1 : idx < (set_pnl e idx P).accounts.size := by rw [s1]; exact hi
  have hX : ∀ X, X = setAcct (set_pnl e idx P) idx
        { acct (set_pnl e idx P) idx with position_size := 0, entry_price := o } →
      Cons X ∧ X.vault = e.vault ∧ (acct X idx).capital ≤ X.c_tot ∧
      clamp_pos_i128 (acct X idx).pnl ≤ X.pnl_pos_tot ∧ idx < X.accounts.size ∧ InI 128 (acct X idx).pnl := by
    intro X hX
    have ax : acct X idx = { acct (set_pnl e idx P) idx with position_size := 0, entry_price := o } := by
      rw [hX]; exact acct_setAcct_ne _ _ idx _ hi1
    have hcapX : (acct X idx).capital = (acct e idx).capital := by rw [ax]; show (acct (set_pnl e idx P) idx).capital = _; rw [a1]
    have hpnlX : (acct X idx).pnl = P := by rw [ax]; show (acct (set_pnl e idx P) idx).pnl = _; rw [a1]
    have hcX : X.c_tot = e.c_tot := by rw [hX]; exact c1
    have hvX : X.vault = e.vault := by rw [hX]; exact v1
    have hpX : X.pnl_pos_tot = (set_pnl e idx P).pnl_pos_tot := by rw [hX]; rfl
    have hsX : X.accounts.size = e.accounts.size := by rw [hX, ← s1]; exact (setAcct_parts _ _ _).2.2.2
    have hiX : X.insurance_fund = e.insurance_fund := by rw [hX]; rfl
    refine ⟨?_, hvX, by rw [hcapX, hcX]; exact hcap, by rw [hpnlX, hpX]; exact hcl, by rw [hsX]; exact hi,
      by rw [hpnlX]; exact hPin⟩
    unfold Cons at *; rw [hcX, hvX, hiX]; exact hc
  obtain ⟨hcX, hvX, hcapX, hpptX, hiX, hpX⟩ := hX _ rfl
  refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
  refine AllPost_someOr_bind _ _ _ _ _ ⟨hcX, hvX⟩ ?_
  intro oi _
  refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
  dsimp only
  split
  · refine AllPost_someOr_bind _ _ _ _ _ ⟨hcX, hvX⟩ ?_
    intro n _
    refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ ⟨hcX, hvX⟩ ?_
    intro sm _
    refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
    exact closeTail_cons M idx abs mk cap e.vault _ hcX hvX hv hcapX hpptX hiX hpX
  · exact closeTail_cons M idx abs mk cap e.vault _ hcX hvX hv hcapX hpptX hiX hpX

/-- Closing a whole position at the oracle (`oracle_close_position_core`, used by every
    liquidation and force-close) never creates money, whatever the outcome: on `Ok`, on the late
    `Overflow` returned after pnl and position are already written (and kept by the crank, which
    swallows it), or on a panic, the vault is unchanged and `c_tot + insurance ≤ vault` still
    holds. Preconditions: conservation before; the vault and `pnl_pos_tot` are `u128`; the
    account's capital is part of `c_tot` and its positive PnL part of `pnl_pos_tot`; `idx` is a
    slot of the slab; the PnL is an `i128` (`Account.WF`). -/
theorem close_core_cons (M idx o : Nat) (e : RiskEngine)
    (hc : Cons e) (hv : e.vault < 2 ^ 128) (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) (hlt : e.pnl_pos_tot < 2 ^ 128)
    (hi : idx < e.accounts.size) (hp : InI 128 (acct e idx).pnl) :
    AllPost (oracle_close_position_core M idx o) e (fun e' => Cons e' ∧ e'.vault = e.vault) := by
  rw [close_core_split]
  refine AllPost_get_bind _ _ _ ?_
  split
  · exact AllPost_pure _ _ _ ⟨hc, rfl⟩
  · exact closeRest_cons M idx o e _ _ _ _ hc hv hcap hppt hlt hi hp

/-- The writes of `oracle_close_position_slice_core` after the mark (`colada.rs:2093–2160`),
    verbatim; its tail is `closeTail`. -/
def sliceRest (M idx o close_abs : Nat) (e : RiskEngine) (pos : Int) (current_abs_pos cap_before : Nat)
    (mark_pnl : Int) : EngM ClosedOutcome := do
  let new_pnl := i128_sat_add (acct e idx).pnl mark_pnl
  let e := set_pnl e idx new_pnl
  let new_abs_pos := u128_sat_sub current_abs_pos close_abs
  let e := setAcct e idx { acct e idx with
    position_size := if pos > 0 then (new_abs_pos : Int) else -(new_abs_pos : Int) }
  set e
  let oi ← someOr (u128_checked_sub e.total_open_interest close_abs) .Overflow
  let e := { e with total_open_interest := oi }
  set e
  if (acct e idx).is_lp then
    let new_pos := (acct e idx).position_size
    let n ← someOr ((i128_checked_sub e.net_lp_pos pos).bind (fun v => i128_checked_add v new_pos))
      .Overflow
    set { e with net_lp_pos := n }
    let e ← get
    let s ← someOr (u128_checked_sub e.lp_sum_abs close_abs) .Overflow
    set { e with lp_sum_abs := s }
  closeTail M idx close_abs mark_pnl cap_before

/-- Helper: `oracle_close_position_slice_core` is the read, the delegation to the full close and the mark, followed by `sliceRest` (by `rfl`). -/
theorem slice_core_split (M idx o c : Nat) :
    oracle_close_position_slice_core M idx o c = (do
      let e ← get
      let pos := (acct e idx).position_size
      let current_abs_pos := (saturating_abs_i128 pos).toNat
      if c = 0 ∨ current_abs_pos = 0 then return ClosedOutcome.noClose (acct e idx).capital
      if c ≥ current_abs_pos then return ← oracle_close_position_core M idx o
      let entry := (acct e idx).entry_price
      let cap_before := (acct e idx).capital
      let diff : Int := if pos > 0 then i128_sat_sub o entry else i128_sat_sub entry o
      sliceRest M idx o c e pos current_abs_pos cap_before
        (match (i128_checked_mul diff c).bind (fun v => i128_checked_div v 1000000) with
          | some p => p
          | none => -u128_to_i128_clamped cap_before)) := rfl

/-- Helper. -/
theorem AllPost_ite {α : Type} (c : Prop) [Decidable c] (a b : EngM α) (e : RiskEngine) (Q : RiskEngine → Prop)
    (ha : c → AllPost a e Q) (hb : ¬c → AllPost b e Q) : AllPost (if c then a else b) e Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

/-- Helper: writing the closed account (PnL through `set_pnl`, capital unchanged) keeps the
    per-account side conditions of conservation. -/
theorem write_inv (e : RiskEngine) (idx : Nat) (P : Int) (a : Account)
    (hc : Cons e) (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) (hlt : e.pnl_pos_tot < 2 ^ 128)
    (hi : idx < e.accounts.size) (hp : InI 128 (acct e idx).pnl) (hPin : InI 128 P)
    (hac : a.capital = (acct e idx).capital) (hap : a.pnl = P) :
    let X := setAcct (set_pnl e idx P) idx a
    Cons X ∧ X.vault = e.vault ∧ (acct X idx).capital ≤ X.c_tot ∧
      clamp_pos_i128 (acct X idx).pnl ≤ X.pnl_pos_tot ∧ idx < X.accounts.size ∧ InI 128 (acct X idx).pnl := by
  intro X
  have ⟨v1, i1, c1, s1, _, _, _⟩ := set_pnl_parts e idx P hi
  have hcl := set_pnl_clamp e idx P hPin hp hppt hlt
  have hi1 : idx < (set_pnl e idx P).accounts.size := by rw [s1]; exact hi
  have ax : acct X idx = a := acct_setAcct_ne _ _ idx _ hi1
  have hsX : X.accounts.size = e.accounts.size := by rw [← s1]; exact (setAcct_parts _ _ _).2.2.2
  refine ⟨?_, v1, ?_, ?_, by rw [hsX]; exact hi, by rw [ax, hap]; exact hPin⟩
  · show (set_pnl e idx P).c_tot + (set_pnl e idx P).insurance_fund.balance ≤ (set_pnl e idx P).vault
    rw [c1, i1, v1]; exact hc
  · rw [ax, hac]; show _ ≤ (set_pnl e idx P).c_tot; rw [c1]; exact hcap
  · rw [ax, hap]; exact hcl

/-- Helper: the writes of a partial close after the mark keep conservation in every outcome. -/
theorem sliceRest_cons (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cap : Nat) (mk : Int)
    (hc : Cons e) (hv : e.vault < 2 ^ 128) (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) (hlt : e.pnl_pos_tot < 2 ^ 128)
    (hi : idx < e.accounts.size) (hp : InI 128 (acct e idx).pnl) :
    AllPost (sliceRest M idx o c e pos cur cap mk) e (fun e' => Cons e' ∧ e'.vault = e.vault) := by
  unfold sliceRest
  generalize hP : i128_sat_add (acct e idx).pnl mk = P
  have hPin : InI 128 P := by rw [← hP]; exact satI_inI _
  have ⟨_, _, _, _, a1, _, _⟩ := set_pnl_parts e idx P hi
  obtain ⟨hcX, hvX, hcapX, hpptX, hiX, hpX⟩ := write_inv e idx P
    { acct (set_pnl e idx P) idx with
      position_size := if pos > 0 then ((u128_sat_sub cur c : Nat) : Int) else -((u128_sat_sub cur c : Nat) : Int) }
    hc hcap hppt hlt hi hp hPin
    (by show (acct (set_pnl e idx P) idx).capital = _; rw [a1])
    (by show (acct (set_pnl e idx P) idx).pnl = _; rw [a1])
  refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
  refine AllPost_someOr_bind _ _ _ _ _ ⟨hcX, hvX⟩ ?_
  intro oi _
  refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · show AllPost (someOr _ _ >>= _) _ _
    refine AllPost_someOr_bind _ _ _ _ _ ⟨hcX, hvX⟩ ?_
    intro n _
    refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ ⟨hcX, hvX⟩ ?_
    intro sm _
    refine AllPost_set_bind _ _ _ _ ⟨hcX, hvX⟩ ?_
    exact closeTail_cons M idx c mk cap e.vault _ hcX hvX hv hcapX hpptX hiX hpX
  · exact closeTail_cons M idx c mk cap e.vault _ hcX hvX hv hcapX hpptX hiX hpX

/-- A partial liquidation close (`oracle_close_position_slice_core`, which `liquidate_at_oracle`
    runs first and whose `Overflow` it catches before retrying a full close on the partly written
    state) never creates money, whatever the outcome: the vault is unchanged and
    `c_tot + insurance ≤ vault` still holds. Preconditions as in `close_core_cons`. -/
theorem slice_core_cons (M idx o c : Nat) (e : RiskEngine)
    (hc : Cons e) (hv : e.vault < 2 ^ 128) (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) (hlt : e.pnl_pos_tot < 2 ^ 128)
    (hi : idx < e.accounts.size) (hp : InI 128 (acct e idx).pnl) :
    AllPost (oracle_close_position_slice_core M idx o c) e (fun e' => Cons e' ∧ e'.vault = e.vault) := by
  rw [slice_core_split]
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  split
  · exact AllPost_pure _ _ _ ⟨hc, rfl⟩
  · split
    · have hcore := close_core_cons M idx o e hc hv hcap hppt hlt hi hp
      exact hcore
    · exact sliceRest_cons M idx o c e _ _ _ _ hc hv hcap hppt hlt hi hp

/-- Conservation plus the side conditions on account `idx` that every money-moving step of a
    liquidation needs: the vault and `pnl_pos_tot` are `u128`, the account's capital is part of
    `c_tot`, its positive PnL part of `pnl_pos_tot`, its PnL an `i128`, and `idx` a slot. -/
def Side (idx : Nat) (e : RiskEngine) : Prop :=
  Cons e ∧ e.vault < 2 ^ 128 ∧ (acct e idx).capital ≤ e.c_tot ∧
  clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot ∧ e.pnl_pos_tot < 2 ^ 128 ∧
  idx < e.accounts.size ∧ InI 128 (acct e idx).pnl

/-- Helper: `set_pnl` with an `i128` value keeps `Side` and the vault. -/
theorem side_set_pnl (e : RiskEngine) (idx : Nat) (P : Int) (h : Side idx e) (hP : InI 128 P) :
    Side idx (set_pnl e idx P) ∧ (set_pnl e idx P).vault = e.vault := by
  obtain ⟨hc, hv, hcap, hppt, hlt, hi, hp⟩ := h
  have ⟨v1, i1, c1, s1, a1, _, _⟩ := set_pnl_parts e idx P hi
  have hcl := set_pnl_clamp e idx P hP hp hppt hlt
  refine ⟨⟨?_, by rw [v1]; exact hv, ?_, by rw [a1]; exact hcl, satU_lt _ _, by rw [s1]; exact hi,
    by rw [a1]; exact hP⟩, v1⟩
  · unfold Cons at *; rw [c1, i1, v1]; exact hc
  · rw [a1, c1]; exact hcap

/-- Helper: rewriting the account with the same capital and PnL keeps `Side`. -/
theorem side_setAcct (e : RiskEngine) (idx : Nat) (a : Account) (h : Side idx e)
    (hc : a.capital = (acct e idx).capital) (hp : a.pnl = (acct e idx).pnl) :
    Side idx (setAcct e idx a) ∧ (setAcct e idx a).vault = e.vault := by
  obtain ⟨hc0, hv, hcap, hppt, hlt, hi, hp0⟩ := h
  have ax : acct (setAcct e idx a) idx = a := acct_setAcct_ne _ _ idx _ hi
  have hs : (setAcct e idx a).accounts.size = e.accounts.size := (setAcct_parts _ _ _).2.2.2
  refine ⟨⟨hc0, hv, ?_, ?_, hlt, by rw [hs]; exact hi, by rw [ax, hp]; exact hp0⟩, rfl⟩
  · rw [ax, hc]; exact hcap
  · rw [ax, hp]; exact hppt

/-- Moving `pay ≤ capital` from the account to insurance keeps conservation and the side
    conditions (the vault is unchanged). -/
theorem side_cap_to_ins (e : RiskEngine) (idx pay : Nat) (h : Side idx e) (hpay : pay ≤ (acct e idx).capital) :
    let e1 := set_capital e idx ((acct e idx).capital - pay)
    let e2 : RiskEngine := { e1 with insurance_fund :=
      { balance := u128_sat_add e1.insurance_fund.balance pay,
        fee_revenue := u128_sat_add e1.insurance_fund.fee_revenue pay } }
    Side idx e2 ∧ e2.vault = e.vault := by
  intro e1 e2
  obtain ⟨hc, hv, hcap, hppt, hlt, hi, hp⟩ := h
  unfold Cons at hc
  have ⟨v1, i1, p1, s1, a1, c1⟩ := set_capital_parts e idx ((acct e idx).capital - pay) hi
  have hct : (set_capital e idx ((acct e idx).capital - pay)).c_tot = e.c_tot - pay := by
    rw [c1]; split
    · rw [sat_add_eq _ _ (by omega)]; omega
    · rw [sat_sub_eq _ _ (by omega)]; omega
  have hins : u128_sat_add e1.insurance_fund.balance pay = e.insurance_fund.balance + pay := by
    show u128_sat_add (set_capital e idx ((acct e idx).capital - pay)).insurance_fund.balance pay = _
    rw [i1]; exact sat_add_eq _ _ (by omega)
  have hpnl : (acct e1 idx).pnl = (acct e idx).pnl := by show (acct (set_capital e idx ((acct e idx).capital - pay)) idx).pnl = _; rw [a1]
  have hcp : (acct e1 idx).capital = (acct e idx).capital - pay := by
    show (acct (set_capital e idx ((acct e idx).capital - pay)) idx).capital = _; rw [a1]
  refine ⟨⟨?_, by show (set_capital e idx ((acct e idx).capital - pay)).vault < _; rw [v1]; exact hv, ?_, ?_, ?_, ?_, ?_⟩,
    by show (set_capital e idx ((acct e idx).capital - pay)).vault = _; rw [v1]⟩
  · show e1.c_tot + u128_sat_add e1.insurance_fund.balance pay ≤ e1.vault
    rw [hins]; show (set_capital e idx ((acct e idx).capital - pay)).c_tot + _ ≤ (set_capital e idx ((acct e idx).capital - pay)).vault; rw [hct, v1]; omega
  · show (acct e1 idx).capital ≤ e1.c_tot
    rw [hcp]; show _ ≤ (set_capital e idx ((acct e idx).capital - pay)).c_tot; rw [hct]; omega
  · show clamp_pos_i128 (acct e1 idx).pnl ≤ (set_capital e idx ((acct e idx).capital - pay)).pnl_pos_tot
    rw [hpnl, p1]; exact hppt
  · show (set_capital e idx ((acct e idx).capital - pay)).pnl_pos_tot < _; rw [p1]; exact hlt
  · show idx < (set_capital e idx ((acct e idx).capital - pay)).accounts.size; rw [s1]; exact hi
  · show InI 128 (acct e1 idx).pnl; rw [hpnl]; exact hp

/-- `pay_fee_debt_from_capital` keeps `Side` and the vault. -/
theorem side_pay_fee_debt (e : RiskEngine) (idx : Nat) (h : Side idx e) :
    Side idx (pay_fee_debt_from_capital e idx) ∧ (pay_fee_debt_from_capital e idx).vault = e.vault := by
  unfold pay_fee_debt_from_capital
  simp only
  split
  · split
    · have hpc : min (neg_i128_to_u128 (acct e idx).fee_credits) (acct e idx).capital ≤ (acct e idx).capital :=
        Nat.min_le_right _ _
      have hcl : (acct e idx).capital < 2 ^ 128 := by
        obtain ⟨hc, hv, hcap, _⟩ := h; unfold Cons at hc; omega
      rw [sat_sub_eq _ _ hcl]
      have ⟨h2, v2⟩ := side_cap_to_ins e idx _ h hpc
      exact ⟨(side_setAcct _ idx _ h2 (by rfl) (by rfl)).1, v2⟩
    · exact ⟨h, rfl⟩
  · exact ⟨h, rfl⟩

/-- Helper: `set_capital` moves `c_tot` by exactly the change of capital; `Side` holds after it
    if the new capital is still backed by the vault. -/
theorem side_set_capital (e : RiskEngine) (idx c : Nat) (h : Side idx e)
    (hb : e.c_tot + (c - (acct e idx).capital) + e.insurance_fund.balance ≤ e.vault) :
    Side idx (set_capital e idx c) ∧ (set_capital e idx c).vault = e.vault ∧
      (set_capital e idx c).c_tot = e.c_tot + c - (acct e idx).capital := by
  obtain ⟨hc, hv, hcap, hppt, hlt, hi, hp⟩ := h
  unfold Cons at hc
  have ⟨v1, i1, p1, s1, a1, c1⟩ := set_capital_parts e idx c hi
  have hct : (set_capital e idx c).c_tot = e.c_tot + c - (acct e idx).capital := by
    rw [c1]; split
    · rw [sat_add_eq _ _ (by omega)]; omega
    · rw [sat_sub_eq _ _ (by omega)]; omega
  have hcp : (acct (set_capital e idx c) idx).capital = c := by rw [a1]
  have hpn : (acct (set_capital e idx c) idx).pnl = (acct e idx).pnl := by rw [a1]
  refine ⟨⟨?_, by rw [v1]; exact hv, by rw [hcp, hct]; omega, by rw [hpn, p1]; exact hppt,
    by rw [p1]; exact hlt, by rw [s1]; exact hi, by rw [hpn]; exact hp⟩, v1, hct⟩
  unfold Cons; rw [hct, i1, v1]; omega

/-- The loss half of warmup settlement keeps `Side` and the vault. -/
theorem side_warmLoss (e : RiskEngine) (idx : Nat) (h : Side idx e) :
    Side idx (warmLoss e idx) ∧ (warmLoss e idx).vault = e.vault := by
  unfold warmLoss
  simp only
  split
  · rename_i hneg
    generalize hpay : min (neg_i128_to_u128 (acct e idx).pnl) (acct e idx).capital = pay
    have hpc : pay ≤ (acct e idx).capital := by rw [← hpay]; exact Nat.min_le_right _ _
    have step : Side idx (if pay > 0 then set_pnl (set_capital e idx ((acct e idx).capital - pay)) idx
          (i128_sat_add (acct e idx).pnl (u128_as_i128 pay)) else e) ∧
        (if pay > 0 then set_pnl (set_capital e idx ((acct e idx).capital - pay)) idx
          (i128_sat_add (acct e idx).pnl (u128_as_i128 pay)) else e).vault = e.vault := by
      split
      · have hb : e.c_tot + ((acct e idx).capital - pay - (acct e idx).capital) + e.insurance_fund.balance ≤ e.vault := by
          have := h.1; unfold Cons at this; omega
        have ⟨h1, v1, _⟩ := side_set_capital e idx _ h hb
        have hpn : (acct (set_capital e idx ((acct e idx).capital - pay)) idx).pnl = (acct e idx).pnl := by
          have ⟨_, _, _, _, a1, _⟩ := set_capital_parts e idx ((acct e idx).capital - pay) h.2.2.2.2.2.1
          rw [a1]
        have ⟨h2, v2⟩ := side_set_pnl _ idx (i128_sat_add (acct e idx).pnl (u128_as_i128 pay)) h1 (satI_inI _)
        exact ⟨h2, v2.trans v1⟩
      · exact ⟨h, rfl⟩
    generalize (if pay > 0 then set_pnl (set_capital e idx ((acct e idx).capital - pay)) idx
          (i128_sat_add (acct e idx).pnl (u128_as_i128 pay)) else e) = e2 at step ⊢
    split
    · have ⟨h3, v3⟩ := side_set_pnl e2 idx 0 step.1 (by unfold InI; decide)
      exact ⟨h3, v3.trans step.2⟩
    · exact step
  · exact ⟨h, rfl⟩

/-- Helper: two account writes that keep capital and PnL keep `Side`. -/
theorem side_two_writes (E : RiskEngine) (idx V : Nat) (a1 a2 : Account) (h : Side idx E ∧ E.vault = V)
    (c1 : a1.capital = (acct E idx).capital) (p1 : a1.pnl = (acct E idx).pnl)
    (c2 : a2.capital = (acct (setAcct E idx a1) idx).capital) (p2 : a2.pnl = (acct (setAcct E idx a1) idx).pnl) :
    Side idx (setAcct (setAcct E idx a1) idx a2) ∧ (setAcct (setAcct E idx a1) idx a2).vault = V :=
  ⟨(side_setAcct _ idx _ (side_setAcct E idx a1 h.1 c1 p1).1 c2 p2).1, h.2⟩

/-- The profit half of warmup settlement keeps `Side` and the vault: the capital it creates is
    backed by the vault surplus. -/
theorem side_warmProfit (e e' : RiskEngine) (idx : Nat) (h : Side idx e) (hw : warmProfit e idx = .ok e') :
    Side idx e' ∧ e'.vault = e.vault := by
  unfold warmProfit at hw
  by_cases hpos : (acct e idx).pnl > 0
  · rw [if_pos hpos] at hw
    injection hw with hw
    subst hw
    apply side_two_writes
    rotate_left
    · rfl
    · rfl
    · rfl
    · rfl
    obtain ⟨hc, hv, hcap, hppt, hlt, hi, hp⟩ := h
    have hppt' := hppt
    unfold clamp_pos_i128 at hppt'; rw [if_pos hpos] at hppt'
    have hp0 : 0 < e.pnl_pos_tot := by omega
    have hXle : (min (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))) ≤ (acct e idx).pnl.toNat := by
      have h1 := Nat.min_le_left (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))
      have h2 : u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl ≤ (acct e idx).pnl.toNat := by
        unfold u128_sat_sub satU; split <;> (try split) <;> omega
      omega
    generalize (min (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))) = X at hXle ⊢
    split
    · split
      rename_i _ hn hd hheq
      rw [haircut_eq e hc hv hp0] at hheq
      injection hheq with hn' hd'
      subst hn' hd'
      dsimp only
      rw [if_neg (Nat.pos_iff_ne_zero.mp hp0)]
      have hpay := haircut_payout e hc X (by omega) hp0
      generalize mul_u128 X (min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot) / e.pnl_pos_tot = y at hpay ⊢
      have hin : InI 128 ((acct e idx).pnl - (X : Int)) := by unfold InI at hp ⊢; omega
      have hS : Side idx e := ⟨hc, hv, hcap, hppt, hlt, hi, hp⟩
      have ⟨h1, v1⟩ := side_set_pnl e idx _ hS hin
      have ⟨_, _, c1, _, a1, _, _⟩ := set_pnl_parts e idx ((acct e idx).pnl - (X : Int)) hi
      have ⟨_, i1, _, _, _, _⟩ := set_pnl_parts e idx ((acct e idx).pnl - (X : Int)) hi
      have hcap1 : (acct (set_pnl e idx ((acct e idx).pnl - (X : Int))) idx).capital = (acct e idx).capital := by rw [a1]
      have hb : (set_pnl e idx ((acct e idx).pnl - (X : Int))).c_tot +
          (add_u128 (acct (set_pnl e idx ((acct e idx).pnl - (X : Int))) idx).capital y -
            (acct (set_pnl e idx ((acct e idx).pnl - (X : Int))) idx).capital) +
          (set_pnl e idx ((acct e idx).pnl - (X : Int))).insurance_fund.balance ≤
          (set_pnl e idx ((acct e idx).pnl - (X : Int))).vault := by
        rw [hcap1, c1, i1, v1]
        have := sat_add_le (acct e idx).capital y
        unfold add_u128; omega
      have ⟨h2, v2, _⟩ := side_set_capital _ idx _ h1 hb
      have ⟨h3, v3⟩ := side_pay_fee_debt _ idx h2
      exact ⟨h3, v3.trans (v2.trans v1)⟩
    · exact ⟨⟨hc, hv, hcap, hppt, hlt, hi, hp⟩, rfl⟩
  · rw [if_neg hpos] at hw
    injection hw with hw
    subst hw
    exact ⟨h, rfl⟩

/-- `settle_warmup_to_capital` keeps conservation AND the per-account side conditions
    (`Side`), so it can be chained with the other steps of a liquidation or a crank visit.
    Precondition: `Side` before. -/
theorem side_settle_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : Side idx e)
    (hw : settle_warmup_to_capital M e idx = .ok e') : Side idx e' ∧ e'.vault = e.vault := by
  rw [settle_warmup_split] at hw
  split at hw
  · cases hw
  · have ⟨hL, vL⟩ := side_warmLoss e idx h
    have ⟨h2, v2⟩ := side_warmProfit _ e' idx hL hw
    exact ⟨h2, v2.trans vL⟩

/-- Helper: a successful checked `i128` operation returns an `i128`. -/
theorem chkI_in {x r : Int} (h : chkI 128 x = some r) : InI 128 r := by
  unfold chkI at h; split at h
  · cases h; unfold InI; omega
  · cases h

/-- Helper: an account write that keeps capital and PnL keeps `Side` and the vault. -/
theorem side_write (E : RiskEngine) (idx V : Nat) (a : Account) (h : Side idx E ∧ E.vault = V)
    (c : a.capital = (acct E idx).capital) (p : a.pnl = (acct E idx).pnl) :
    Side idx (setAcct E idx a) ∧ (setAcct E idx a).vault = V :=
  ⟨(side_setAcct E idx a h.1 c p).1, h.2⟩

/-- Funding settlement (`touch_account`) keeps conservation and the side conditions. -/
theorem side_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : Side idx e)
    (ht : touch_account M e idx = .ok e') : Side idx e' ∧ e'.vault = e.vault := by
  unfold touch_account settle_account_funding at ht
  split at ht
  · cases ht
  · dsimp only at ht
    cases hd : i128_checked_sub e.funding_index_qpb_e6 (acct e idx).funding_index with
    | none => rw [hd] at ht; cases ht
    | some d =>
      rw [hd] at ht
      dsimp only at ht
      split at ht
      · cases ht
      · rename_i e1 heq
        injection ht with ht
        subst ht
        have h1 : Side idx e1 ∧ e1.vault = e.vault := by
          split at heq
          · cases hp : funding_payment (acct e idx).position_size d with
            | none => rw [hp] at heq; cases heq
            | some pay =>
              rw [hp] at heq
              dsimp only at heq
              cases hn : i128_checked_sub (acct e idx).pnl pay with
              | none => rw [hn] at heq; cases heq
              | some np =>
                rw [hn] at heq
                injection heq with heq
                subst heq
                exact side_set_pnl e idx np h (chkI_in hn)
          · injection heq with heq
            subst heq
            exact ⟨h, rfl⟩
        apply side_write _ _ _ _ h1 <;> rfl

/-- Best-effort mark settlement keeps conservation and the side conditions. -/
theorem side_mark_best_effort (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : Side idx e)
    (ht : settle_mark_to_oracle_best_effort M e idx o = .ok e') : Side idx e' ∧ e'.vault = e.vault := by
  unfold settle_mark_to_oracle_best_effort at ht
  split at ht
  · cases ht
  · split at ht
    · injection ht with ht; subst ht
      apply side_write _ _ _ _ ⟨h, rfl⟩ <;> rfl
    · split at ht
      · cases ht
      · rename_i mark _
        injection ht with ht; subst ht
        apply side_write _ _ _ _ (side_set_pnl e idx _ h (satI_inI _)) <;> rfl

/-- Restarting warmup keeps conservation and the side conditions. -/
theorem side_update_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : Side idx e)
    (ht : update_warmup_slope M e idx = .ok e') : Side idx e' ∧ e'.vault = e.vault := by
  unfold update_warmup_slope at ht
  split at ht
  · cases ht
  · injection ht with ht; subst ht
    apply side_write _ _ _ _ ⟨h, rfl⟩ <;> rfl

/-- Advancing the clock keeps conservation and the side conditions. -/
theorem side_set_slot (e e' : RiskEngine) (idx now : Nat) (h : Side idx e)
    (ht : set_current_slot_monotonic e now = .ok e') : Side idx e' ∧ e'.vault = e.vault := by
  unfold set_current_slot_monotonic at ht
  split at ht
  · cases ht
  · injection ht with ht; subst ht; exact ⟨h, rfl⟩

/-- Charging the maintenance fee moves at most the capital into insurance and keeps
    conservation and the side conditions. -/
theorem side_charge_maintenance (e : RiskEngine) (idx now dt : Nat) (h : Side idx e) :
    Side idx (charge_maintenance e idx now dt).1 ∧ (charge_maintenance e idx now dt).1.vault = e.vault := by
  unfold charge_maintenance
  dsimp only
  have h1 := side_write e idx e.vault { acct e idx with last_fee_slot := now } ⟨h, rfl⟩ rfl rfl
  generalize setAcct e idx { acct e idx with last_fee_slot := now } = e1 at h1 ⊢
  have h2 := side_write e1 idx e.vault
    { acct e1 idx with fee_credits := i128_sat_sub (acct e1 idx).fee_credits (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) } h1 rfl rfl
  generalize setAcct e1 idx { acct e1 idx with fee_credits := i128_sat_sub (acct e1 idx).fee_credits (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) } = e2 at h2 ⊢
  split
  · have hpc : min (neg_i128_to_u128 (acct e2 idx).fee_credits) (acct e2 idx).capital ≤ (acct e2 idx).capital :=
      Nat.min_le_right _ _
    have hcl : (acct e2 idx).capital < 2 ^ 128 := by
      obtain ⟨⟨hc, hv, hcap, _⟩, _⟩ := h2; unfold Cons at hc; omega
    rw [sat_sub_eq _ _ hcl]
    have ⟨h3, v3⟩ := side_cap_to_ins e2 idx _ h2.1 hpc
    apply side_write _ _ _ _ ⟨h3, v3.trans h2.2⟩ <;> rfl
  · exact h2

/-- The best-effort maintenance fee keeps conservation and the side conditions in every outcome. -/
theorem side_fee_best_effort (M : Nat) (e : RiskEngine) (idx now : Nat) (h : Side idx e) :
    AllPost (fee_best_effortM M idx now) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  unfold settle_maintenance_fee_best_effort_for_crank
  split
  · rename_i r e' paid heq
    refine AllPost_set _ _ _ ?_
    split at heq
    · cases heq
    · dsimp only at heq
      split at heq
      · injection heq with heq; cases heq; exact ⟨h, rfl⟩
      · injection heq with heq
        have hm := side_charge_maintenance e idx now (u64_sat_sub now (acct e idx).last_fee_slot) h
        rw [heq] at hm
        exact hm
  · intro r e' hx; cases hx; exact ⟨h, rfl⟩

/-- Helper. -/
theorem AllPost_weaken {α : Type} (m : EngM α) (e : RiskEngine) (Q R : RiskEngine → Prop)
    (h : AllPost m e Q) (hQR : ∀ x, Q x → R x) : AllPost m e R :=
  fun r e' hx => hQR e' (h r e' hx)

/-- The settlement run before a liquidation (`touch_account_for_liquidation`: funding,
    mark, warmup restart, maintenance fee) keeps conservation, the vault and the side conditions
    in every outcome. Precondition: `Side` before. -/
theorem side_touch_liq (M idx now o : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (touch_account_for_liquidation M idx now o) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold touch_account_for_liquidation
  refine AllPost_liftStep_bind _ _ _ _ ⟨h, rfl⟩ ?_
  intro e1 h1
  have ⟨s1, v1⟩ := side_touch M e e1 idx h h1
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_liftStep_bind _ _ _ _ ⟨s1, v1⟩ ?_
  intro e2 h2
  have ⟨s2, v2⟩ := side_mark_best_effort M e1 e2 idx o s1 h2
  refine AllPost_get_bind _ _ _ ?_
  have hfee : ∀ e3 : RiskEngine, Side idx e3 → e3.vault = e.vault →
      AllPost (fee_best_effortM M idx now) e3 (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
    intro e3 s3 v3
    exact AllPost_weaken _ _ _ _ (side_fee_best_effort M e3 idx now s3) (fun x hx => ⟨hx.1, hx.2.trans v3⟩)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_liftStep_bind _ _ _ _ ⟨s2, v2.trans v1⟩ ?_
    intro e3 h3
    have ⟨s3, v3⟩ := side_update_slope M e2 e3 idx s2 h3
    exact hfee e3 s3 (v3.trans (v2.trans v1))
  · exact hfee e2 s2 (v2.trans v1)

/-- Helper: the end of a close keeps `Side` in every outcome. -/
theorem closeTail_side (M idx abs : Nat) (mk : Int) (cap V : Nat) (E : RiskEngine)
    (h : Side idx E ∧ E.vault = V) :
    AllPost (closeTail M idx abs mk cap) E (fun e' => Side idx e' ∧ e'.vault = V) := by
  unfold closeTail
  refine AllPost_liftStep_bind _ _ _ _ h ?_
  intro e1 h1
  have ⟨s1, v1⟩ := side_settle_warmup M E e1 idx h.1 h1
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  split
  · have ⟨s2, v2⟩ := side_set_pnl e1 idx 0 s1 (by unfold InI; decide)
    refine AllPost_set_bind _ _ _ _ ⟨s2, v2.trans (v1.trans h.2)⟩ ?_
    refine AllPost_get_bind _ _ _ ?_
    exact AllPost_pure _ _ _ ⟨s2, v2.trans (v1.trans h.2)⟩
  · refine AllPost_get_bind _ _ _ ?_
    exact AllPost_pure _ _ _ ⟨s1, v1.trans h.2⟩

/-- Helper: the writes of a full close keep `Side` in every outcome. -/
theorem closeRest_side (M idx o : Nat) (e : RiskEngine) (pos : Int) (abs cap : Nat) (mk : Int)
    (h : Side idx e) :
    AllPost (closeRest M idx o e pos abs cap mk) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold closeRest
  generalize hP : i128_sat_add (acct e idx).pnl mk = P
  have hPin : InI 128 P := by rw [← hP]; exact satI_inI _
  have hX := side_write (set_pnl e idx P) idx e.vault
    { acct (set_pnl e idx P) idx with position_size := 0, entry_price := o }
    (side_set_pnl e idx P h hPin) rfl rfl
  refine AllPost_set_bind _ _ _ _ hX ?_
  refine AllPost_someOr_bind _ _ _ _ _ hX ?_
  intro oi _
  refine AllPost_set_bind _ _ _ _ hX ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_someOr_bind _ _ _ _ _ hX ?_
    intro n _
    refine AllPost_set_bind _ _ _ _ hX ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ hX ?_
    intro sm _
    refine AllPost_set_bind _ _ _ _ hX ?_
    exact closeTail_side M idx abs mk cap e.vault _ hX
  · exact closeTail_side M idx abs mk cap e.vault _ hX

/-- A full close at the oracle keeps conservation, the vault and the side conditions in every
    outcome. Precondition: `Side` before. -/
theorem close_core_side (M idx o : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (oracle_close_position_core M idx o) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  rw [close_core_split]
  refine AllPost_get_bind _ _ _ ?_
  split
  · exact AllPost_pure _ _ _ ⟨h, rfl⟩
  · exact closeRest_side M idx o e _ _ _ _ h

/-- Helper: the writes of a partial close keep `Side` in every outcome. -/
theorem sliceRest_side (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cap : Nat) (mk : Int)
    (h : Side idx e) :
    AllPost (sliceRest M idx o c e pos cur cap mk) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold sliceRest
  generalize hP : i128_sat_add (acct e idx).pnl mk = P
  have hPin : InI 128 P := by rw [← hP]; exact satI_inI _
  have hX := side_write (set_pnl e idx P) idx e.vault
    { acct (set_pnl e idx P) idx with
      position_size := if pos > 0 then ((u128_sat_sub cur c : Nat) : Int) else -((u128_sat_sub cur c : Nat) : Int) }
    (side_set_pnl e idx P h hPin) rfl rfl
  refine AllPost_set_bind _ _ _ _ hX ?_
  refine AllPost_someOr_bind _ _ _ _ _ hX ?_
  intro oi _
  refine AllPost_set_bind _ _ _ _ hX ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · show AllPost (someOr _ _ >>= _) _ _
    refine AllPost_someOr_bind _ _ _ _ _ hX ?_
    intro n _
    refine AllPost_set_bind _ _ _ _ hX ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ hX ?_
    intro sm _
    refine AllPost_set_bind _ _ _ _ hX ?_
    exact closeTail_side M idx c mk cap e.vault _ hX
  · exact closeTail_side M idx c mk cap e.vault _ hX

/-- A partial close keeps conservation, the vault and the side conditions in every outcome
    (so the full close that `liquidate_at_oracle` retries after its `Overflow` starts from a
    conserving state). Precondition: `Side` before. -/
theorem slice_core_side (M idx o c : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (oracle_close_position_slice_core M idx o c) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  rw [slice_core_split]
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  split
  · exact AllPost_pure _ _ _ ⟨h, rfl⟩
  · split
    · exact close_core_side M idx o e h
    · exact sliceRest_side M idx o c e _ _ _ _ h

/-- The liquidation fee keeps conservation, the vault and the side conditions in every
    outcome. Precondition: `Side` before. -/
theorem charge_fee_side (idx t o paid : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (charge_liquidation_fee_delta idx t o paid) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  intro r e' hx
  rw [charge_fee_exec] at hx
  cases hf : liquidation_fee_for_abs e t o with
  | none => rw [hf] at hx; cases hx; exact ⟨h, rfl⟩
  | some raw =>
    rw [hf] at hx
    dsimp only at hx
    split at hx
    · cases hx; exact ⟨h, rfl⟩
    · split at hx
      · cases hx; exact ⟨h, rfl⟩
      · cases hx
        have hpc : min (u128_sat_sub (min raw e.params.liquidation_fee_cap) paid) (acct e idx).capital ≤
            (acct e idx).capital := Nat.min_le_right _ _
        have hcl : (acct e idx).capital < 2 ^ 128 := by
          obtain ⟨hc, hv, hcap, _⟩ := h; unfold Cons at hc; omega
        rw [sat_sub_eq _ _ hcl]
        exact side_cap_to_ins e idx _ h hpc

/-- Helper: `tryR` turns an `Err` into an `Ok (Err)` on the same state; a panic still propagates. -/
theorem exec_tryR {α : Type} (m : EngM α) (E : RiskEngine) :
    (tryR m).exec E = match m.exec E with
      | (.ok a, s) => (.ok (.ok a), s)
      | (.error (.err x), s) => (.ok (.error x), s)
      | (.error .panic, s) => (.error .panic, s) := by
  unfold tryR EngM.exec
  cases h : m E with
  | mk r s =>
    cases r with
    | ok a =>
      simp [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.mk, ExceptT.run, bind,
        ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.run, pure, ExceptT.pure, StateT.pure, h]
    | error x =>
      cases x <;>
      simp [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.mk, ExceptT.run, bind,
        ExceptT.bind, ExceptT.bindCont, StateT.bind, StateT.run, pure, ExceptT.pure, StateT.pure, h, panicM,
        throw, throwThe, MonadExceptOf.throw]

/-- Helper. -/
theorem AllPost_tryR_bind {α β : Type} (m : EngM α) (f : Except RiskError α → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (hm : AllPost m E Q) (hf : ∀ r E', Q E' → AllPost (f r) E' Q) :
    AllPost (tryR m >>= f) E Q := by
  intro r e' hx
  rw [exec_bind, exec_tryR] at hx
  cases h : m.exec E with
  | mk r1 s =>
    rw [h] at hx
    have hs := hm _ _ h
    cases r1 with
    | ok a => exact hf _ s hs r e' hx
    | error x =>
      cases x with
      | err x => exact hf _ s hs r e' hx
      | panic => cases hx; exact hs

/-- Helper. -/
theorem AllPost_throw_bind {α β : Type} (err : RiskError) (f : α → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (h : Q E) : AllPost (throwR err >>= f) E Q := by
  intro r e' hx; rw [exec_bind] at hx; cases hx; exact h

/-- Helper. -/
theorem AllPost_modify_bind {β : Type} (g : RiskEngine → RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (h : AllPost (f ()) (g E) Q) : AllPost (modify g >>= f) E Q := by
  intro r e' hx; rw [exec_bind] at hx; exact h r e' hx

/-- Helper. -/
theorem AllPost_jp {β γ : Type} (J : β → EngM γ) (f : (β → EngM γ) → EngM γ) (E : RiskEngine)
    (P Q : RiskEngine → Prop) (hJ : ∀ b E', P E' → AllPost (J b) E' Q)
    (hf : ∀ j : β → EngM γ, (∀ b E', P E' → AllPost (j b) E' Q) → AllPost (f j) E Q) :
    AllPost (have jp := J; f jp) E Q := hf J hJ

/-- Helper. -/
theorem AllPost_jp3 {γ : Type} (J : Unit → Nat → Nat → EngM γ) (f : (Unit → Nat → Nat → EngM γ) → EngM γ)
    (E : RiskEngine) (P Q : RiskEngine → Prop) (hJ : ∀ u a b E', P E' → AllPost (J u a b) E' Q)
    (hf : ∀ j : Unit → Nat → Nat → EngM γ, (∀ u a b E', P E' → AllPost (j u a b) E' Q) → AllPost (f j) E Q) :
    AllPost (have jp := J; f jp) E Q := hf J hJ

/-- Helper. -/
theorem AllPost_bind_post {α β : Type} (m : EngM α) (f : α → EngM β) (E : RiskEngine) (Q : RiskEngine → Prop)
    (hm : AllPost m E Q) (hf : ∀ a E', Q E' → AllPost (f a) E' Q) : AllPost (m >>= f) E Q :=
  AllPost_bind m f E Q hm (fun a e1 h1 => hf a e1 (hm _ _ h1))

/-- A liquidation (`liquidate_at_oracle`, `colada.rs:2242`) never creates money: whatever the
    path (nothing to do, settlement only, partial close, partial close failing with `Overflow`
    and retried as a full close from the partly written state, follow-up full close, fees) and
    whatever the outcome (`Ok`, `Err` after writes as the crank sees it, panic), the vault is
    unchanged and `c_tot + insurance ≤ vault` still holds; the account keeps the side
    conditions. Precondition: `Side idx` before (conservation; vault and `pnl_pos_tot` are
    `u128`; the account's capital and positive PnL are part of `c_tot` and `pnl_pos_tot`; its PnL
    is an `i128`; `idx` is a slot). -/
theorem liquidate_side (M idx now o : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (liquidate_at_oracle M idx now o) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold liquidate_at_oracle
  refine AllPost_liftStep_bind _ _ _ _ ⟨h, rfl⟩ ?_
  intro e1 h1
  have ⟨s1, v1⟩ := side_set_slot e e1 idx now h h1
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ ⟨s1, v1⟩) (fun _ => ?_)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_throw_bind _ _ _ _ ⟨s1, v1⟩) (fun _ => ?_)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ ⟨s1, v1⟩) (fun _ => ?_)
  refine AllPost_bind_post _ _ _ _
    (AllPost_weaken _ _ _ _ (side_touch_liq M idx now o e1 s1) (fun x hx => ⟨hx.1, hx.2.trans v1⟩)) ?_
  intro _ e2 s2
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s2) (fun _ => ?_)
  split
  rename_i c full _
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s2) (fun _ => ?_)
  lift_lets
  intro j2 j
  have hj2 : ∀ u a b E4, (Side idx E4 ∧ E4.vault = e.vault) →
      AllPost (j2 u a b) E4 (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
    intro u a b E4 s4
    simp only [j2]
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ s4
  have hj : ∀ out E', (Side idx E' ∧ E'.vault = e.vault) →
      AllPost (j out) E' (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
    intro outcome E' sE
    simp only [j]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ sE) (fun _ => ?_)
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _
      (AllPost_weaken _ _ _ _ (charge_fee_side idx _ o 0 E' sE.1) (fun x hx => ⟨hx.1, hx.2.trans sE.2⟩)) ?_
    intro fee E3 s3
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E3 s3
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E3 s3
    refine AllPost_bind_post _ _ _ _
      (AllPost_weaken _ _ _ _ (close_core_side M idx o E3 s3.1) (fun x hx => ⟨hx.1, hx.2.trans s3.2⟩)) ?_
    intro fb E5 s5
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E5 s5
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _
      (AllPost_weaken _ _ _ _ (charge_fee_side idx _ o _ E5 s5.1) (fun x hx => ⟨hx.1, hx.2.trans s5.2⟩)) ?_
    intro x E6 s6
    exact hj2 () (u128_sat_add outcome.abs_pos fb.abs_pos) x E6 s6
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_bind_post _ _ _ _
      (AllPost_weaken _ _ _ _ (close_core_side M idx o e2 s2.1) (fun x hx => ⟨hx.1, hx.2.trans s2.2⟩)) ?_
    intro out E' sE
    exact hj out E' sE
  · refine AllPost_tryR_bind _ _ _ _
      (AllPost_weaken _ _ _ _ (slice_core_side M idx o c e2 s2.1) (fun x hx => ⟨hx.1, hx.2.trans s2.2⟩)) ?_
    intro r E' sE
    split
    · refine AllPost_bind_post _ _ _ _ (AllPost_pure _ _ _ sE) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · refine AllPost_bind_post _ _ _ _
        (AllPost_weaken _ _ _ _ (close_core_side M idx o E' sE.1) (fun x hx => ⟨hx.1, hx.2.trans sE.2⟩)) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · exact AllPost_throw_bind _ _ _ _ sE

/-- Checked mark settlement (`settle_mark_to_oracle`) keeps conservation and the side conditions. -/
theorem side_mark_checked (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : Side idx e)
    (ht : settle_mark_to_oracle M e idx o = .ok e') : Side idx e' ∧ e'.vault = e.vault := by
  unfold settle_mark_to_oracle at ht
  split at ht
  · cases ht
  · split at ht
    · injection ht with ht; subst ht
      apply side_write _ _ _ _ ⟨h, rfl⟩ <;> rfl
    · split at ht
      · cases ht
      · rename_i mark _
        split at ht
        · cases ht
        · rename_i np hn
          injection ht with ht; subst ht
          apply side_write _ _ _ _ (side_set_pnl e idx np h (chkI_in hn)) <;> rfl

/-- `settle_maintenance_fee` keeps conservation, the vault and the side conditions in every
    outcome, including the `Undercollateralized` returned after the fee is written. -/
theorem side_settle_maintenance (M idx now o : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (settle_maintenance_fee M idx now o) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold settle_maintenance_fee
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · exact AllPost_throw_bind _ _ _ _ ⟨h, rfl⟩
  · show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ ⟨h, rfl⟩) (fun _ => ?_)
    have hm := side_charge_maintenance e idx now (u64_sat_sub now (acct e idx).last_fee_slot) h
    generalize charge_maintenance e idx now (u64_sat_sub now (acct e idx).last_fee_slot) = r at hm ⊢
    obtain ⟨E1, paid⟩ := r
    refine AllPost_set_bind _ _ _ _ hm ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ hm)
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_throw_bind _ _ _ _ hm) (fun _ => AllPost_pure _ _ _ hm)

/-- `touch_account_full` (`colada.rs:2604`: funding, mark, warmup restart, maintenance fee,
    warmup conversion, fee-debt sweep, margin check) never creates money: in every outcome the
    vault is unchanged and conservation and the side conditions hold. Precondition: `Side` before. -/
theorem side_touch_full (M idx now o : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (touch_account_full M idx now o) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold touch_account_full
  refine AllPost_liftStep_bind _ _ _ _ ⟨h, rfl⟩ ?_
  intro e1 h1
  have ⟨s1, v1⟩ := side_set_slot e e1 idx now h h1
  refine AllPost_liftStep_bind _ _ _ _ ⟨s1, v1⟩ ?_
  intro e2 h2
  have ⟨s2, v2⟩ := side_touch M e1 e2 idx s1 h2
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_liftStep_bind _ _ _ _ ⟨s2, v2.trans v1⟩ ?_
  intro e3 h3
  have ⟨s3, v3⟩ := side_mark_checked M e2 e3 idx o s2 h3
  refine AllPost_get_bind _ _ _ ?_
  have rest : ∀ E, Side idx E → E.vault = e.vault →
      AllPost (do
        let _ ← settle_maintenance_fee M idx now o
        liftStep (fun e => settle_warmup_to_capital M e idx)
        modify (fun e => pay_fee_debt_from_capital e idx)
        let e ← get
        if (acct e idx).position_size ≠ 0 then
          if !is_above_maintenance_margin_mtm e (acct e idx) o then
            throwR .Undercollateralized) E (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
    intro E sE vE
    refine AllPost_bind_post _ _ _ _
      (AllPost_weaken _ _ _ _ (side_settle_maintenance M idx now o E sE) (fun x hx => ⟨hx.1, hx.2.trans vE⟩)) ?_
    intro _ E1 sE1
    refine AllPost_liftStep_bind _ _ _ _ sE1 ?_
    intro E2 hE2
    have ⟨sE2, vE2⟩ := side_settle_warmup M E1 E2 idx sE1.1 hE2
    refine AllPost_modify_bind _ _ _ _ ?_
    have ⟨sE3, vE3⟩ := side_pay_fee_debt E2 idx sE2
    refine AllPost_get_bind _ _ _ ?_
    have q : Side idx (pay_fee_debt_from_capital E2 idx) ∧ (pay_fee_debt_from_capital E2 idx).vault = e.vault :=
      ⟨sE3, vE3.trans (vE2.trans sE1.2)⟩
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ q)
    show AllPost (if _ then _ else _) _ _
    exact AllPost_ite _ _ _ _ _ (fun _ => fun r e' hx => by cases hx; exact q) (fun _ => AllPost_pure _ _ _ q)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_liftStep_bind _ _ _ _ ⟨s3, v3.trans (v2.trans v1)⟩ ?_
    intro e4 h4
    have ⟨s4, v4⟩ := side_update_slope M e3 e4 idx s3 h4
    exact rest e4 s4 (v4.trans (v3.trans (v2.trans v1)))
  · exact rest e3 s3 (v3.trans (v2.trans v1))

/-- The settlement before a force-realize close keeps conservation, the vault and the side
    conditions in every outcome. -/
theorem side_touch_force (M idx now o : Nat) (e : RiskEngine) (h : Side idx e) :
    AllPost (touch_account_for_force_realize M idx now o) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold touch_account_for_force_realize
  refine AllPost_liftStep_bind _ _ _ _ ⟨h, rfl⟩ ?_
  intro e1 h1
  have ⟨s1, v1⟩ := side_touch M e e1 idx h h1
  refine AllPost_liftStep_bind _ _ _ _ ⟨s1, v1⟩ ?_
  intro e2 h2
  have ⟨s2, v2⟩ := side_mark_checked M e1 e2 idx o s1 h2
  exact AllPost_weaken _ _ _ _ (side_fee_best_effort M e2 idx now s2) (fun x hx => ⟨hx.1, hx.2.trans (v2.trans v1)⟩)

/-- Helper. -/
theorem AllPost_liftStep (g : RiskEngine → Result RiskEngine) (e : RiskEngine) (Q : RiskEngine → Prop)
    (he : Q e) (h : ∀ e1, g e = .ok e1 → Q e1) : AllPost (liftStep g) e Q := by
  unfold liftStep
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i e1 heq; exact AllPost_set _ _ _ (h e1 heq)
  · intro r e' hx; cases hx; exact he

/-- Helper. -/
theorem AllPost_panic {α : Type} (e : RiskEngine) (Q : RiskEngine → Prop) (he : Q e) :
    AllPost (panicM : EngM α) e Q := by
  intro r e' hx; cases hx; exact he

/-- Helper: reading an account (or panicking past the slab) moves no money. -/
theorem AllPost_accountAt (idx : Nat) (e : RiskEngine) (Q : RiskEngine → Prop) (he : Q e) :
    AllPost (accountAt idx) e Q := by
  unfold accountAt
  refine AllPost_get_bind _ _ _ ?_
  split
  · exact AllPost_pure _ _ _ he
  · exact AllPost_panic _ _ he

/-- Helper. -/
theorem AllPost_strict {α : Type} (o : Option α) (e : RiskEngine) (Q : RiskEngine → Prop) (he : Q e) :
    AllPost (strict o) e Q := by
  unfold strict
  split
  · exact AllPost_pure _ _ _ he
  · exact AllPost_panic _ _ he

/-- The crank's warmup conversion (error ignored) keeps conservation and the side conditions. -/
theorem side_warmup_for_crank (M : Nat) (e : RiskEngine) (idx : Nat) (h : Side idx e) :
    Side idx (settle_warmup_to_capital_for_crank M e idx) ∧
      (settle_warmup_to_capital_for_crank M e idx).vault = e.vault := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact side_settle_warmup M e e' idx h heq
  · exact ⟨h, rfl⟩

/-- One visit of the keeper crank to an occupied slot (`colada.rs:1773–1858`: maintenance fee,
    funding, warmup, liquidation, dust force-close, force-realize, LP tracking, with every error
    swallowed as in the Rust) never creates money: whatever path and outcome, the vault is
    unchanged and conservation and the side conditions of the visited account hold. Precondition:
    `Side idx` before. Chaining visits of different slots needs the aggregate invariant
    `c_tot = Σ capital` (see Open). -/
theorem side_crank_visit (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (e : RiskEngine) (h : Side idx e) :
    AllPost (crank_visit M idx now o fra s) e (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, (Side idx E ∧ E.vault = e.vault) →
      AllPost (j2 u s) E (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
    intro u s E sE
    simp only [j2]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E' sE'
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine AllPost_modify_bind _ _ _ _ ?_
      exact AllPost_pure _ _ _ sE'
    · exact AllPost_pure _ _ _ sE'
  clear_value j2
  have hj3 : ∀ u s E, (Side idx E ∧ E.vault = e.vault) →
      AllPost (j3 u s) E (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
    intro u s E sE
    simp only [j3]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _
      (AllPost_weaken _ _ _ _ (side_touch_force M idx now o E1 s1.1) (fun x hx => ⟨hx.1, hx.2.trans s1.2⟩)) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _
        (AllPost_weaken _ _ _ _ (close_core_side M idx o E2 s2.1) (fun x hx => ⟨hx.1, hx.2.trans s2.2⟩)) ?_
      intro r3 E3 s3
      split
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        refine AllPost_modify_bind _ _ _ _ ?_
        exact hj2 _ _ _ s4
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        exact hj2 _ _ _ s4
    · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E2 _ s2) ?_
      intro n E4 s4
      exact hj2 _ _ _ s4
  clear_value j3
  lift_lets
  intro j4
  have hj4 : ∀ u s E, (Side idx E ∧ E.vault = e.vault) →
      AllPost (j4 u s) E (fun e' => Side idx e' ∧ e'.vault = e.vault) := by
    intro u s E sE
    simp only [j4]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _
      (AllPost_weaken _ _ _ _ (side_touch_liq M idx now o E1 s1.1) (fun x hx => ⟨hx.1, hx.2.trans s1.2⟩)) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _
      (AllPost_weaken _ _ _ _ (close_core_side M idx o E2 s2.1) (fun x hx => ⟨hx.1, hx.2.trans s2.2⟩)) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ s3
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_weaken _ _ _ _ (side_fee_best_effort M e idx now h) (fun x hx => hx)) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => by
      have ⟨a, b⟩ := side_touch M E1 e2 idx s1.1 h2; exact ⟨a, b.trans s1.2⟩)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have ⟨s3, v3⟩ := side_warmup_for_crank M E2 idx s2.1
  have s3' : Side idx (settle_warmup_to_capital_for_crank M E2 idx) ∧
      (settle_warmup_to_capital_for_crank M E2 idx).vault = e.vault := ⟨s3, v3.trans s2.2⟩
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3')
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3') ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_weaken _ _ _ _ (liquidate_side M idx now o E4 s4.1) (fun x hx => ⟨hx.1, hx.2.trans s4.2⟩)) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6

/-- One crank loop run (`colada.rs:1765–1876`) entered with budget left and fewer than
    `MAX_ACCOUNTS` slots scanned returns, on success, a cursor that is a real slot index
    (`< MAX_ACCOUNTS`), so the next crank resumes at an account that exists. -/
theorem crank_loop_idx_lt (M now o : Nat) (fra : Bool) (hM : 0 < M) (fuel : Nat) (s : CrankLoop)
    (hp : s.accounts_processed < ACCOUNTS_PER_CRANK) (hs : s.slots_scanned < M) :
    OkPost (crank_loop M now o fra (fuel + 1) s) (fun r => r.idx < M) := by
  simp only [crank_loop]
  rw [if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega)]
  apply OkPost_bind; intro w
  have hrec : ∀ s2 : CrankLoop, s2.idx < M → OkPost (crank_loop M now o fra fuel s2) (fun r => r.idx < M) := by
    intro s2 h2
    exact OkPost_mono _ _ _ (crank_loop_idx M now o fra hM fuel s2) (fun r hr => by
      rcases hr with h | h
      · rw [h]; exact h2
      · exact h)
  split
  · apply OkPost_bind; intro x
    apply OkPost_bind; intro g
    split
    · exact OkPost_pure _ _ (mask_lt _ _ hM)
    · exact hrec _ (mask_lt _ _ hM)
  · apply OkPost_bind; intro g
    split
    · exact OkPost_pure _ _ (mask_lt _ _ hM)
    · exact hrec _ (mask_lt _ _ hM)

/-- Helper: reading a bitmap word (or panicking past it) moves no money and writes nothing. -/
theorem AllPost_usedWord (b : Nat) (e : RiskEngine) (Q : RiskEngine → Prop) (he : Q e) :
    AllPost (usedWord b) e Q := by
  unfold usedWord
  refine AllPost_get_bind _ _ _ ?_
  split
  · exact AllPost_pure _ _ _ he
  · exact AllPost_panic _ _ he

/-- Charging the maintenance fee of one account never moves the crank cursor. -/
theorem charge_maintenance_cursor (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.crank_cursor = e.crank_cursor := by
  unfold charge_maintenance; dsimp only; split <;> rfl

/-- The crank's best-effort maintenance settlement of one account never moves the crank cursor,
    in every outcome. -/
theorem settle_for_crank_cursor (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) : e'.crank_cursor = e.crank_cursor := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have := charge_maintenance_cursor e idx now (u64_sat_sub now (acct e idx).last_fee_slot)
      rw [h] at this; exact this

/-- The dust scan of `garbage_collect_dust` (`colada.rs:1568–1638`) never moves the crank cursor,
    in every outcome, whatever slots it visits. -/
theorem gc_scan_cursor (M start c : Nat) (l : List Nat) :
    ∀ (acc : List Nat) (e : RiskEngine), e.crank_cursor = c →
      AllPost (gc_scan M start l acc) e (fun e' => e'.crank_cursor = c) := by
  induction l with
  | nil => intro acc e hc; exact AllPost_pure _ _ _ hc
  | cons offset rest ih =>
    intro acc e hc
    simp only [gc_scan]
    split
    · exact AllPost_pure _ _ _ hc
    refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ hc) ?_
    intro w E1 h1
    split
    · exact ih _ _ h1
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ h1) ?_
    intro a E2 h2
    split
    · exact ih _ _ h2
    refine AllPost_get_bind _ _ _ ?_
    split
    · rename_i e' p heq
      have hX : e'.crank_cursor = c := (settle_for_crank_cursor M _ e' _ _ p heq).trans h2
      refine AllPost_set_bind _ _ _ _ hX ?_
      refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ hX) ?_
      intro a E4 h4
      split
      · exact ih _ _ h4
      refine AllPost_get_bind _ _ _ ?_
      split
      · refine AllPost_set_bind _ _ _ _ h4 ?_
        refine AllPost_get_bind _ _ _ ?_
        split
        · refine AllPost_set_bind _ _ _ _ h4 ?_
          exact ih _ _ h4
        · exact ih _ _ h4
      · refine AllPost_get_bind _ _ _ ?_
        split
        · refine AllPost_set_bind _ _ _ _ h4 ?_
          exact ih _ _ h4
        · exact ih _ _ h4
    · refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ h2) ?_
      intro a E4 h4
      split
      · exact ih _ _ h4
      refine AllPost_get_bind _ _ _ ?_
      split
      · refine AllPost_set_bind _ _ _ _ h4 ?_
        refine AllPost_get_bind _ _ _ ?_
        split
        · refine AllPost_set_bind _ _ _ _ h4 ?_
          exact ih _ _ h4
        · exact ih _ _ h4
      · refine AllPost_get_bind _ _ _ ?_
        split
        · refine AllPost_set_bind _ _ _ _ h4 ?_
          exact ih _ _ h4
        · exact ih _ _ h4

/-- Freeing dust slots (returning them to the free list) never moves the crank cursor. -/
theorem foldl_free_cursor (l : List Nat) : ∀ e : RiskEngine, (l.foldl free_slot e).crank_cursor = e.crank_cursor := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

/-- `garbage_collect_dust` (`colada.rs:1568`) leaves the crank cursor where the sweep put it, in
    every outcome: garbage collection cannot make the next crank skip or repeat accounts. -/
theorem gc_cursor_frame (M : Nat) (e : RiskEngine) :
    AllPost (garbage_collect_dust M) e (fun e' => e'.crank_cursor = e.crank_cursor) := by
  unfold garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind_post _ _ _ _ (gc_scan_cursor M _ _ _ _ e rfl) ?_
  intro l E1 h1
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  rw [foldl_free_cursor]; exact h1

/-- `P` holds of the result and the state of every `Ok` run of `m` from `e`. -/
def OkSt {α : Type} (m : EngM α) (e : RiskEngine) (P : α → RiskEngine → Prop) : Prop :=
  ∀ a e', m.exec e = (.ok a, e') → P a e'

/-- Helper. -/
theorem OkSt_bind {α β : Type} (m : EngM α) (f : α → EngM β) (e : RiskEngine) (P : β → RiskEngine → Prop)
    (h : ∀ a e1, m.exec e = (.ok a, e1) → OkSt (f a) e1 P) : OkSt (m >>= f) e P := by
  intro b e' hx
  rw [exec_bind] at hx
  cases h1 : m.exec e with
  | mk r e1 =>
    rw [h1] at hx
    cases r with
    | ok a => exact h a e1 h1 b e' hx
    | error x => cases hx

/-- Helper. -/
theorem OkSt_pure {α : Type} (a : α) (e : RiskEngine) (P : α → RiskEngine → Prop) (h : P a e) :
    OkSt (pure a) e P := by
  intro b e' hx; rw [exec_pure] at hx; cases hx; exact h

/-- Helper. -/
theorem OkSt_ite {α : Type} (c : Prop) [Decidable c] (a b : EngM α) (e : RiskEngine) (P : α → RiskEngine → Prop)
    (ha : c → OkSt a e P) (hb : ¬c → OkSt b e P) : OkSt (if c then a else b) e P := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

/-- Helper. -/
theorem OkSt_modify_bind {β : Type} (g : RiskEngine → RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) (h : OkSt (f ()) (g E) P) : OkSt (modify g >>= f) E P := by
  intro b e' hx; rw [exec_bind] at hx; exact h b e' hx

/-- The `as u16` cast of the cursor (`colada.rs:1870`) is exact for any slot index of a market
    with at most `2^16` accounts, so storing the cursor never wraps it to another account. -/
theorem usize_as_u16_lt (x M : Nat) (hM : MaxAccountsOk M) (h : x < M) : usize_as_u16 x = x := by
  obtain ⟨k, rfl, hk⟩ := hM
  unfold usize_as_u16 wrapU
  have : x < 2 ^ 16 := Nat.lt_of_lt_of_le h hk
  omega

/-- Helper. -/
theorem OkSt_get_bind {β : Type} (f : RiskEngine → EngM β) (E : RiskEngine) (P : β → RiskEngine → Prop)
    (h : OkSt (f E) E P) : OkSt (get >>= f) E P := by
  intro b e' hx; rw [exec_bind, exec_get] at hx; exact h b e' hx

/-- Helper. -/
theorem OkSt_set_bind {β : Type} (x : RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) (h : OkSt (f ()) x P) : OkSt (set x >>= f) E P := by
  intro b e' hx; rw [exec_bind, exec_set] at hx; exact h b e' hx

/-- Helper: an `Err` never satisfies an `Ok`-only obligation. -/
theorem OkSt_throw_bind {α β : Type} (err : RiskError) (f : α → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) : OkSt (throwR err >>= f) E P := by
  intro b e' hx; rw [exec_bind] at hx; cases hx

/-- The loop as `keeper_crank` starts it (nothing processed, nothing scanned, fuel
    `MAX_ACCOUNTS`) returns a cursor that survives the `u16` cast as a real slot index. -/
theorem crank_loop_sweep_idx_lt (M now o : Nat) (fra : Bool) (hM : MaxAccountsOk M) (s0 s : CrankLoop)
    (E E' : RiskEngine) (h0 : s0.accounts_processed = 0) (h1 : s0.slots_scanned = 0)
    (hs : (crank_loop M now o fra M s0).exec E = (.ok s, E')) : usize_as_u16 s.idx < M := by
  have hpos : 0 < M := by obtain ⟨k, rfl, _⟩ := hM; exact Nat.two_pow_pos k
  obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have h := crank_loop_idx_lt M now o fra hpos m s0 (by rw [h0]; decide) (by rw [h1]; exact hpos)
  rw [← hm] at h
  have hlt := h E s E' hs
  rw [usize_as_u16_lt _ _ hM hlt]; exact hlt

set_option hygiene false in
macro "kc_step" : tactic => `(tactic| first
  | (with_reducible refine OkSt_modify_bind _ _ _ _ ?_)
  | (with_reducible refine OkSt_get_bind _ _ _ ?_)
  | (with_reducible refine OkSt_set_bind _ _ _ _ ?_)
  | (with_reducible refine OkSt_throw_bind _ _ _ _)
  | (with_reducible refine OkSt_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible show OkSt (crank_loop _ _ _ _ _ _ >>= _) _ _
     with_reducible refine OkSt_bind _ _ _ _ ?_
     intro s Es hs
     have hc := crank_loop_sweep_idx_lt _ _ _ _ ‹MaxAccountsOk _› _ _ _ _ rfl rfl hs)
  | (with_reducible show OkSt (garbage_collect_dust _ >>= _) _ _
     with_reducible refine OkSt_bind _ _ _ _ ?_
     intro n E7 h7
     with_reducible refine OkSt_get_bind _ _ _ ?_
     exact OkSt_pure _ _ _ ⟨by rw [gc_cursor_frame _ _ _ _ h7]; exact hc, rfl⟩)
  | (with_reducible refine OkSt_bind _ _ _ _ ?_
     intro _ _ _))

/-- Every successful `keeper_crank` (`colada.rs:1703`) stores a crank cursor that is a real slot
    (`< MAX_ACCOUNTS`) and reports exactly that cursor in `last_cursor`: after any crank, the next
    one resumes at an existing account, and keepers see where it is. Precondition: the slab
    size is a power of two at most `2^16` (`MaxAccountsOk`, the `MAX_ACCOUNTS` constraint of
    `colada.rs` that the `ACCOUNT_IDX_MASK` wrap relies on). -/
theorem keeper_crank_cursor (M caller now o : Nat) (rate : Int) (ap : Bool) (hM : MaxAccountsOk M)
    (e : RiskEngine) :
    OkSt (keeper_crank M caller now o rate ap) e
      (fun r e' => e'.crank_cursor < M ∧ r.last_cursor = e'.crank_cursor) := by
  unfold keeper_crank
  simp only
  repeat' kc_step

/-- Finding 1 (`colada.rs:2419`): once more than `31_536_000` slots have passed since the last
    accrual while the stored rate is nonzero, `accrue_funding` fails for every oracle price and at
    every later slot. No funding can ever be charged again, and the stored rate cannot be
    reset through this path. -/
theorem accrue_funding_wedge (e : RiskEngine) (now o : Nat)
    (hdt : e.last_funding_slot + FUNDING_MAX_DT < now) (hr : e.funding_rate_bps_per_slot_last ≠ 0) :
    ∃ err, accrue_funding e now o = .error err := by
  have hd : u64_sat_sub now e.last_funding_slot > FUNDING_MAX_DT := by
    unfold u64_sat_sub satU FUNDING_MAX_DT at *
    split
    · omega
    · split <;> omega
  unfold accrue_funding
  rw [if_neg (by omega), if_neg (by omega)]
  split
  · exact ⟨_, rfl⟩
  · dsimp only
    split
    · exact ⟨_, rfl⟩
    · first
        | (rw [if_pos hd, if_neg hr]; exact ⟨_, rfl⟩)
        | (rw [if_neg hr]; exact ⟨_, rfl⟩)

/-- Helper: a successful `liftStep g` is exactly a successful `g`. -/
theorem liftStep_exec_ok (g : RiskEngine → Result RiskEngine) (e e' : RiskEngine) (a : Unit)
    (h : (liftStep g).exec e = (.ok a, e')) : g e = .ok e' := by
  unfold liftStep at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  cases hg : g e with
  | ok x => rw [hg, exec_set] at h; cases h; rfl
  | error err => rw [hg] at h; cases h

/-- Finding 1 at the entry point: in that state `keeper_crank` (`colada.rs:1703`, accrual at
    :1730 before the rate update at :1734) never succeeds, whatever the caller, the oracle and
    the new rate. Every later slot satisfies the same hypothesis, so the crank is blocked for
    good, and with it every operation gated by `require_fresh_crank`. Hypotheses: exactly the
    wedge condition (elapsed slots above the cap, nonzero stored rate); nothing else. -/
theorem keeper_crank_wedged (M caller now o : Nat) (rate : Int) (ap : Bool) (e : RiskEngine)
    (hdt : e.last_funding_slot + FUNDING_MAX_DT < now) (hr : e.funding_rate_bps_per_slot_last ≠ 0) :
    OkSt (keeper_crank M caller now o rate ap) e (fun _ _ => False) := by
  unfold keeper_crank
  simp only
  refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_throw_bind _ _ _ _) (fun _ => ?_)
  refine OkSt_bind _ _ _ _ ?_
  intro _ E1 h1
  have h1' := liftStep_exec_ok _ _ _ _ h1
  have hE1 : E1.last_funding_slot = e.last_funding_slot ∧
      E1.funding_rate_bps_per_slot_last = e.funding_rate_bps_per_slot_last := by
    unfold set_current_slot_monotonic at h1'
    split at h1'
    · cases h1'
    · cases h1'; exact ⟨rfl, rfl⟩
  have key : ∀ E2 : RiskEngine, E2.last_funding_slot = e.last_funding_slot →
      E2.funding_rate_bps_per_slot_last = e.funding_rate_bps_per_slot_last →
      ∀ a E3, (liftStep fun e => accrue_funding e now o).exec E2 = (.ok a, E3) → False := by
    intro E2 h2a h2b a E3 h3
    have h3' := liftStep_exec_ok _ _ _ _ h3
    obtain ⟨err, herr⟩ := accrue_funding_wedge E2 now o (by rw [h2a]; exact hdt) (by rw [h2b]; exact hr)
    rw [herr] at h3'; cases h3'
  refine OkSt_get_bind _ _ _ ?_
  refine OkSt_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine OkSt_set_bind _ _ _ _ ?_
    refine OkSt_bind _ _ _ _ ?_
    intro _ E3 h3
    exact (key _ (by exact hE1.1) (by exact hE1.2) _ _ h3).elim
  · refine OkSt_bind _ _ _ _ ?_
    intro _ E3 h3
    exact (key _ (by exact hE1.1) (by exact hE1.2) _ _ h3).elim

/-- Finding 2 (`colada.rs:1946`, `2270–2316`), the decision points on concrete numbers. Market:
    maintenance 500 bps, buffer 100 bps, liquidation fee 100 bps, `min_liquidation_abs` 0.
    Account after the liquidation touch: long 10^6 units marked to the oracle 950_000, capital
    20_000, so equity is 20_000. The partial close keeps 350_876 units (it closes 649_124). With
    no fee, that remainder is above the 600 bps target. The fee on the slice (6_167) is charged first,
    leaving 13_833, which is below the target. So the fallback closes everything and the fee is
    9_500 on the full position. The partial path ignores the fee it is about to charge.
    Hypotheses: the four parameter values of the example. -/
theorem liq_partial_ignores_fee (e : RiskEngine) (hmm : e.params.maintenance_margin_bps = 500)
    (hb : e.params.liquidation_buffer_bps = 100) (hmin : e.params.min_liquidation_abs = 0)
    (hf : e.params.liquidation_fee_bps = 100) :
    compute_liquidation_close_amount e
        { empty_account with capital := 20000, position_size := 1000000, entry_price := 950000 }
        950000 = (649124, false) ∧
    liquidation_fee_for_abs e 649124 950000 = some 6167 ∧
    is_above_margin_bps_mtm e
        { empty_account with capital := 13833, position_size := 1000000 - 649124, entry_price := 950000 } 950000 600 = false ∧
    is_above_margin_bps_mtm e
        { empty_account with capital := 20000, position_size := 1000000 - 649124, entry_price := 950000 } 950000 600 = true ∧
    liquidation_fee_for_abs e 1000000 950000 = some 9500 := by
  have hz : effective_pos_pnl e 0 = 0 := by simp [effective_pos_pnl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [compute_liquidation_close_amount, account_equity_mtm_at_oracle, empty_account, hz,
      hmm, hb, hmin]
    decide
  · unfold liquidation_fee_for_abs
    rw [hf]
    decide
  · simp only [is_above_margin_bps_mtm, account_equity_mtm_at_oracle, empty_account, hz]
    decide
  · simp only [is_above_margin_bps_mtm, account_equity_mtm_at_oracle, empty_account, hz]
    decide
  · unfold liquidation_fee_for_abs
    rw [hf]
    decide

/-- Finding 4 (`colada.rs:1220`, `1284`; common body `charge_maintenance`): when
    `maintenance_fee_per_slot × dt` reaches `u128::MAX`, `due as i128` wraps to −1. Charging the
    fee then CREDITS the account one unit, and nothing is taken from capital. Hypotheses: the
    saturated product (needs `maintenance_fee_per_slot ≥ 2^64`, which `sanitize_params` does
    not refuse), a real slot, non-negative fee credits below `i128::MAX`. -/
theorem charge_maintenance_wrap_credits (e : RiskEngine) (idx now dt : Nat)
    (hidx : idx < e.accounts.size) (hdue : 2 ^ 128 - 1 ≤ e.params.maintenance_fee_per_slot * dt)
    (hfc0 : 0 ≤ (acct e idx).fee_credits) (hfc1 : (acct e idx).fee_credits < I128_MAX) :
    (acct (charge_maintenance e idx now dt).1 idx).fee_credits = (acct e idx).fee_credits + 1 ∧
    (charge_maintenance e idx now dt).2 = 0 := by
  have hd : u128_sat_mul e.params.maintenance_fee_per_slot dt = 2 ^ 128 - 1 := by
    unfold u128_sat_mul satU
    have h2 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by rfl
    rw [h2] at hdue ⊢
    split
    · omega
    · split
      · rfl
      · omega
  have hw : u128_as_i128 (2 ^ 128 - 1) = -1 := by unfold u128_as_i128 wrapI wrapU; rfl
  have hs : i128_sat_sub (acct e idx).fee_credits (-1) = (acct e idx).fee_credits + 1 := by
    unfold i128_sat_sub satI
    unfold I128_MAX at hfc1
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  unfold charge_maintenance
  simp only [hd, hw]
  have h1 : idx < (setAcct e idx { acct e idx with last_fee_slot := now }).accounts.size := by
    rw [setAcct_size]; exact hidx
  rw [acct_setAcct_same _ _ _ h1, acct_setAcct_same _ _ _ hidx]
  simp only [hs]
  have h2 : ¬ ((acct e idx).fee_credits + 1 < 0) := by omega
  rw [if_neg h2]
  simp only
  rw [acct_setAcct_same _ _ _ h1]
  exact ⟨rfl, trivial⟩

/-- Finding 7 (`colada.rs:2373`), arithmetic core: the `debug_assert!` condition
    `slope > 0 || avail_gross < period` holds exactly when `period > 0` or there is profit to vest.
    It cannot fire for a nonzero period. It does fire for `period = 0` with no profit. -/
theorem warmup_assert_iff (period ag : Nat) :
    ((if period > 0 then ag / period else ag) > 0 ∨ ag < period) ↔ (period > 0 ∨ ag > 0) := by
  by_cases hp : period > 0
  · rw [if_pos hp]
    refine ⟨fun _ => Or.inl hp, fun _ => ?_⟩
    by_cases ha : ag < period
    · exact Or.inr ha
    · exact Or.inl (Nat.div_pos (by omega) hp)
  · rw [if_neg hp]; omega

/-- Finding 7 on the specification: for the slope `update_warmup_slope` (`colada.rs:2354`)
    stores, the debug assertion holds iff the warmup period is nonzero or the account has profit
    to vest. `sanitize_params` forces `period ≥ 1` (`colada.rs:666–667`), so on any sanitized
    market the assertion checks nothing. Precondition: `idx` is a real slot. -/
theorem update_warmup_slope_assert (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (hidx : idx < e.accounts.size) (h : update_warmup_slope M e idx = .ok e') :
    let ag := sub_u128 (clamp_pos_i128 (acct e idx).pnl) (acct e idx).reserved_pnl
    ((acct e' idx).warmup_slope_per_step > 0 ∨ ag < e.params.warmup_period_slots) ↔
      (e.params.warmup_period_slots > 0 ∨ ag > 0) := by
  intro ag
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h
    rw [acct_setAcct_same _ _ _ hidx]
    exact warmup_assert_iff _ _

/-- Finding 8 (`colada.rs:2571–2584`) and the design note at :69: within the protocol bounds the
    mark never overflows. `|pos| ≤ MAX_POSITION_ABS = 10^20` (enforced at :3007/:3061/:3161) and
    entry and oracle at most `MAX_ORACLE_PRICE = 10^15` (every `entry_price` write stores a
    validated oracle price: :2192, :2546, :2566, :2580, :2596, :3357, :3363). The product is then
    at most `10^35 < 2^127`, so `mark_pnl_for_position` returns the exact truncated mark. The `?`
    that contradicts the comment can therefore never fail. -/
theorem mark_pnl_no_overflow (pos : Int) (entry oracle : Nat)
    (hp : pos.natAbs ≤ MAX_POSITION_ABS) (he : entry ≤ MAX_ORACLE_PRICE)
    (ho : oracle ≤ MAX_ORACLE_PRICE) :
    mark_pnl_for_position pos entry oracle = .ok ((((oracle : Int) - entry) * pos).tdiv 1000000) := by
  unfold MAX_POSITION_ABS at hp
  unfold MAX_ORACLE_PRICE at he ho
  have h127 : (2 : Int) ^ (128 - 1) = 170141183460469231731687303715884105728 := by rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by rfl
  have hpos : InI 128 pos := by unfold InI; rw [h127]; omega
  have hmin : pos ≠ I128_MIN := by unfold I128_MIN; omega
  have he' : InU 64 entry := by unfold InU; rw [h64]; omega
  have ho' : InU 64 oracle := by unfold InU; rw [h64]; omega
  rw [mark_pnl_exact _ _ _ hpos hmin he' ho', if_pos]
  have hd : ((oracle : Int) - entry).natAbs ≤ 1000000000000000 := by omega
  have hb : (((oracle : Int) - entry) * pos).natAbs ≤ 1000000000000000 * 100000000000000000000 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hd hp
  unfold InI; rw [h127]; omega

/-- Helper: a saturated `i128` value fits `i128`. -/
theorem satI_InI (x : Int) : InI 128 (satI 128 x) := by
  unfold satI InI
  split
  · omega
  · split <;> omega

/-- Helper: a well-formed engine has exactly `MAX_ACCOUNTS` slots. -/
theorem WF_size (M : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) : e.accounts.size = M :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Helper: stamping a `u64` fee slot on an account keeps the engine well formed. -/
theorem WF_fee_slot (M : Nat) (e : RiskEngine) (idx now : Nat) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) (hn : InU 64 now) :
    RiskEngine.WF M (setAcct e idx { acct e idx with last_fee_slot := now }) := by
  apply setAcct_WF _ _ _ _ h
  have ha := acct_WF M e idx h hi
  unfold Account.WF at *
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, _⟩ := ha
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, hn⟩

/-- Helper: writing saturated fee credits keeps the engine well formed. -/
theorem WF_fee_credits (M : Nat) (e : RiskEngine) (idx : Nat) (x : Int) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) :
    RiskEngine.WF M (setAcct e idx { acct e idx with fee_credits := satI 128 x }) := by
  apply setAcct_WF _ _ _ _ h
  have ha := acct_WF M e idx h hi
  unfold Account.WF at *
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, _, b15⟩ := ha
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, satI_InI x, b15⟩

/-- Helper: `set_capital` with a `u128` value keeps the engine well formed (`c_tot` saturates
    within `u128`). -/
theorem KeeperLocal.set_capital_WF (M : Nat) (e : RiskEngine) (idx c : Nat) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) (hc : InU 128 c) : RiskEngine.WF M (set_capital e idx c) := by
  unfold set_capital
  apply setAcct_WF
  · unfold RiskEngine.WF at *
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, _, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩ := h
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩
    show InU 128 (if _ then _ else _)
    split
    · exact satU_lt 128 _
    · exact satU_lt 128 _
  · have ha := acct_WF M e idx h hi
    unfold Account.WF at *
    obtain ⟨b1, _, b3⟩ := ha
    exact ⟨b1, hc, b3⟩

/-- Helper: saturated insurance balance and fee revenue keep the engine well formed. -/
theorem WF_insurance (M : Nat) (e : RiskEngine) (b r : Int) (h : RiskEngine.WF M e) :
    RiskEngine.WF M { e with insurance_fund := { balance := satU 128 b, fee_revenue := satU 128 r } } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, _, a3⟩ := h
  exact ⟨a1, ⟨satU_lt 128 _, satU_lt 128 _⟩, a3⟩

/-- The maintenance-fee charge (`colada.rs:1190`/`1257`, common body) keeps every field within
    its Rust width: fee credits, capital, `c_tot`, the insurance balance and fee revenue all
    saturate. Preconditions: `idx` is a real slot; `now` is a `u64` (its Rust type). -/
theorem charge_maintenance_WF (M : Nat) (e : RiskEngine) (idx now dt : Nat)
    (h : RiskEngine.WF M e) (hi : idx < e.accounts.size) (hn : InU 64 now) :
    RiskEngine.WF M (charge_maintenance e idx now dt).1 := by
  unfold charge_maintenance
  have h1 := WF_fee_slot M e idx now h hi hn
  have hi1 : idx < (setAcct e idx { acct e idx with last_fee_slot := now }).accounts.size := by
    rw [setAcct_size]; exact hi
  have h2 := WF_fee_credits M _ idx
    ((acct (setAcct e idx { acct e idx with last_fee_slot := now }) idx).fee_credits -
      u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) h1 hi1
  simp only
  split
  · simp only
    apply WF_fee_credits
    · apply WF_insurance
      apply set_capital_WF
      · exact h2
      · simp only [setAcct_size]; exact hi
      · exact satU_lt 128 _
    · simp only [set_capital, setAcct_size]; exact hi
  · exact h2

/-- `settle_maintenance_fee` (`colada.rs:1190`) leaves a well-formed engine in EVERY outcome,
    including the `Undercollateralized` error raised after the fee is written. Precondition: `now`
    is a `u64` (its Rust type). -/
theorem settle_maintenance_WF (M idx now o : Nat) (e : RiskEngine) (h : RiskEngine.WF M e)
    (hn : InU 64 now) : AllPost (settle_maintenance_fee M idx now o) e (RiskEngine.WF M) := by
  unfold settle_maintenance_fee
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_throw_bind _ _ _ _ h) (fun hc => ?_)
  have hi : idx < e.accounts.size := by rw [WF_size M e h]; omega
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h) (fun _ => ?_)
  have hw := charge_maintenance_WF M e idx now (u64_sat_sub now (acct e idx).last_fee_slot) h hi hn
  revert hw
  generalize charge_maintenance e idx now (u64_sat_sub now (acct e idx).last_fee_slot) = r
  rcases r with ⟨e1, paid⟩
  intro hw
  refine AllPost_set_bind _ _ _ _ hw ?_
  repeat' first
    | exact AllPost_pure _ _ _ hw
    | (refine AllPost_throw_bind _ _ _ _ hw)
    | (show AllPost (if _ then _ else _) _ _
       refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))

/-- The crank's maintenance charge (`colada.rs:1257`) keeps the engine well formed. Precondition:
    `now` is a `u64`. -/
theorem best_effort_maintenance_WF (M idx now : Nat) (e e' : RiskEngine) (p : Nat)
    (h : RiskEngine.WF M e) (hn : InU 64 now)
    (he : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) :
    RiskEngine.WF M e' := by
  unfold settle_maintenance_fee_best_effort_for_crank at he
  split at he
  · cases he
  · rename_i hc
    have hi : idx < e.accounts.size := by rw [WF_size M e h]; omega
    simp only at he
    split at he
    · cases he; exact h
    · have hw := charge_maintenance_WF M e idx now (u64_sat_sub now (acct e idx).last_fee_slot) h hi hn
      injection he with he'
      have h1 := congrArg Prod.fst he'
      simp only at h1
      rw [← h1]; exact hw

/-- Helper: in a well-formed engine every index below `MAX_ACCOUNTS` is a slot. -/
theorem WF_idx (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e) (hi : idx < M) :
    idx < e.accounts.size := by rw [WF_size M e h]; exact hi

/-- `pay_fee_debt_from_capital` (`colada.rs:1319`) keeps the engine well formed (every written
    amount saturates). Precondition: `idx < MAX_ACCOUNTS`. -/
theorem pay_fee_debt_WF (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hi : idx < M) : RiskEngine.WF M (pay_fee_debt_from_capital e idx) := by
  unfold pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · apply WF_fee_credits
      · apply WF_insurance
        exact set_capital_WF M e idx _ h (WF_idx M e idx h hi) (satU_lt 128 _)
      · simp only [set_capital, setAcct_size]; exact WF_idx M e idx h hi
    · exact h
  · exact h

/-- The loss half of `settle_warmup_to_capital` keeps the engine well formed. Precondition:
    `idx < MAX_ACCOUNTS`. -/
theorem warmLoss_WF (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hi : idx < M) : RiskEngine.WF M (warmLoss e idx) := by
  have hi0 := WF_idx M e idx h hi
  have hc : InU 128 (acct e idx).capital := (acct_WF M e idx h hi0).2.1
  unfold warmLoss
  dsimp only
  split
  · have h1 : ∀ E : RiskEngine, RiskEngine.WF M E →
        RiskEngine.WF M (if (acct E idx).pnl < 0 then set_pnl E idx 0 else E) := by
      intro E hE
      split
      · exact set_pnl_WF M E idx 0 hE (WF_idx M E idx hE hi) (by unfold InI; decide)
      · exact hE
    apply h1
    split
    · have h2 := set_capital_WF M e idx ((acct e idx).capital - min (neg_i128_to_u128 (acct e idx).pnl) (acct e idx).capital) h hi0
        (by unfold InU at hc ⊢; omega)
      exact set_pnl_WF M _ idx _ h2 (WF_idx M _ idx h2 hi) (satI_InI _)
    · exact h
  · exact h

/-- Helper: writing a `u64` start slot and a `u128` slope keeps the engine well formed. -/
theorem WF_started_slope (M : Nat) (e : RiskEngine) (idx t s : Nat) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) (ht : InU 64 t) (hs : InU 128 s) :
    RiskEngine.WF M (setAcct e idx { acct e idx with warmup_started_at_slot := t, warmup_slope_per_step := s }) := by
  apply setAcct_WF _ _ _ _ h
  have ha := acct_WF M e idx h hi
  unfold Account.WF at *
  obtain ⟨b1, b2, b3, b4, b5, _, _, b8, b9, b10, b11, b12, b13, b14, b15⟩ := ha
  exact ⟨b1, b2, b3, b4, b5, ht, hs, b8, b9, b10, b11, b12, b13, b14, b15⟩

/-- Helper: the warmup slope `avail / period` (or `avail`) fits `u128` when `avail` does. -/
theorem slope_InU (period n : Nat) (hn : InU 128 n) :
    InU 128 (if period > 0 then n / period else n) := by
  unfold InU at *
  split
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn
  · exact hn

/-- The profit half of `settle_warmup_to_capital` keeps the engine well formed: the converted
    amount never exceeds the positive PnL, so `pnl − x` stays an `i128`; capital and the
    aggregates saturate. Precondition: `idx < MAX_ACCOUNTS`. -/
theorem warmProfit_WF (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hi : idx < M) (hw : warmProfit e idx = .ok e') : RiskEngine.WF M e' := by
  have hi0 := WF_idx M e idx h hi
  have hp : InI 128 (acct e idx).pnl := (acct_WF M e idx h hi0).2.2.2.1
  unfold warmProfit at hw
  by_cases hpos : (acct e idx).pnl > 0
  · rw [if_pos hpos] at hw
    injection hw with hw
    subst hw
    have hX : (min (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))) ≤ (acct e idx).pnl.toNat := by
      have h1 := Nat.min_le_left (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))
      have h2 : u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl ≤ (acct e idx).pnl.toNat := by
        unfold u128_sat_sub satU; split <;> (try split) <;> omega
      omega
    generalize (min (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl) (acct e idx).warmup_slope_per_step (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))) = X at hX ⊢
    have hmid : ∀ E : RiskEngine, RiskEngine.WF M E →
        RiskEngine.WF M
          (let E := setAcct E idx { acct E idx with warmup_started_at_slot := E.current_slot }
           let new_pnl := (acct E idx).pnl
           let new_avail := if new_pnl > 0 then u128_sat_sub new_pnl.toNat (acct E idx).reserved_pnl else 0
           let slope := if E.params.warmup_period_slots > 0 then new_avail / E.params.warmup_period_slots else new_avail
           setAcct E idx { acct E idx with warmup_slope_per_step := slope }) := by
      intro E hE
      have hiE := WF_idx M E idx hE hi
      have hcs : InU 64 E.current_slot := hE.2.2.2.1
      have h1 : RiskEngine.WF M (setAcct E idx { acct E idx with warmup_started_at_slot := E.current_slot }) := by
        apply setAcct_WF _ _ _ _ hE
        have ha := acct_WF M E idx hE hiE
        unfold Account.WF at *
        obtain ⟨b1, b2, b3, b4, b5, _, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := ha
        exact ⟨b1, b2, b3, b4, b5, hcs, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
      dsimp only
      apply setAcct_WF _ _ _ _ h1
      have ha := acct_WF M _ idx h1 (WF_idx M _ idx h1 hi)
      unfold Account.WF at *
      obtain ⟨b1, b2, b3, b4, b5, b6, _, b8, b9, b10, b11, b12, b13, b14, b15⟩ := ha
      refine ⟨b1, b2, b3, b4, b5, b6, ?_, b8, b9, b10, b11, b12, b13, b14, b15⟩
      apply slope_InU
      split
      · exact satU_lt 128 _
      · unfold InU; exact Nat.two_pow_pos 128
    apply hmid
    split
    · split
      rename_i hx hn hd hheq
      dsimp only
      have hin : InI 128 ((acct e idx).pnl - (X : Int)) := by unfold InI at hp ⊢; omega
      have h1 := set_pnl_WF M e idx _ h hi0 hin
      apply pay_fee_debt_WF M _ idx _ hi
      apply set_capital_WF M _ idx _ h1 (WF_idx M _ idx h1 hi)
      unfold add_u128 u128_sat_add; exact satU_lt 128 _
    · exact h
  · rw [if_neg hpos] at hw
    injection hw with hw
    subst hw
    exact h

/-- `settle_warmup_to_capital` (`colada.rs:3490`) keeps the engine well formed. No
    precondition. -/
theorem settle_warmup_WF (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hw : settle_warmup_to_capital M e idx = .ok e') : RiskEngine.WF M e' := by
  rw [settle_warmup_split] at hw
  split at hw
  · cases hw
  · rename_i hu
    have hi : idx < M := is_used_lt (by simpa using hu)
    exact warmProfit_WF M _ e' idx (warmLoss_WF M e idx h hi) hi hw

/-- `set_current_slot_monotonic` (`colada.rs:711`) keeps the engine well formed. Precondition:
    `now` is a `u64` (its Rust type). -/
theorem set_slot_WF (M : Nat) (e e' : RiskEngine) (now : Nat) (h : RiskEngine.WF M e)
    (hn : InU 64 now) (hs : set_current_slot_monotonic e now = .ok e') : RiskEngine.WF M e' := by
  unfold set_current_slot_monotonic at hs
  split at hs
  · cases hs
  · injection hs with hs
    subst hs
    unfold RiskEngine.WF at *
    obtain ⟨a1, a2, a3, _, a5⟩ := h
    exact ⟨a1, a2, a3, hn, a5⟩

/-- Helper: writing a `u64` entry price keeps the engine well formed. -/
theorem WF_entry (M : Nat) (e : RiskEngine) (idx o : Nat) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) (ho : InU 64 o) :
    RiskEngine.WF M (setAcct e idx { acct e idx with entry_price := o }) := by
  apply setAcct_WF _ _ _ _ h
  have ha := acct_WF M e idx h hi
  unfold Account.WF at *
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, _, b10, b11, b12, b13, b14, b15⟩ := ha
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, ho, b10, b11, b12, b13, b14, b15⟩

/-- `settle_mark_to_oracle` (`colada.rs:2539`) keeps the engine well formed: the new PnL is a
    checked `i128` sum. Precondition: the oracle is a `u64` (its Rust type). -/
theorem settle_mark_WF (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : RiskEngine.WF M e)
    (ho : InU 64 o) (hs : settle_mark_to_oracle M e idx o = .ok e') : RiskEngine.WF M e' := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  · have hi : idx < M := by omega
    split at hs
    · injection hs with hs; subst hs
      exact WF_entry M e idx o h (WF_idx M e idx h hi) ho
    · split at hs
      · cases hs
      · rename_i mark _
        cases hc : i128_checked_add (acct e idx).pnl mark with
        | none => rw [hc] at hs; cases hs
        | some np =>
          rw [hc] at hs
          injection hs with hs; subst hs
          have h1 := set_pnl_WF M e idx np h (WF_idx M e idx h hi) (chkI_in hc)
          exact WF_entry M _ idx o h1 (WF_idx M _ idx h1 hi) ho

/-- `update_warmup_slope` (`colada.rs:2354`) keeps the engine well formed. No precondition. -/
theorem update_slope_WF (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hs : update_warmup_slope M e idx = .ok e') : RiskEngine.WF M e' := by
  unfold update_warmup_slope at hs
  split at hs
  · cases hs
  · rename_i hu
    have hi : idx < M := is_used_lt (by simpa using hu)
    injection hs with hs; subst hs
    have hi0 := WF_idx M e idx h hi
    apply setAcct_WF _ _ _ _ h
    have ha := acct_WF M e idx h hi0
    unfold Account.WF at *
    obtain ⟨b1, b2, b3, b4, b5, _, _, b8, b9, b10, b11, b12, b13, b14, b15⟩ := ha
    refine ⟨b1, b2, b3, b4, b5, h.2.2.2.1, ?_, b8, b9, b10, b11, b12, b13, b14, b15⟩
    apply slope_InU
    unfold sub_u128 u128_sat_sub; exact satU_lt 128 _

/-- `touch_account_full` (`colada.rs:2604`) leaves a well-formed engine in EVERY outcome: `Ok`,
    every early error, and the final `Undercollateralized` raised after funding, mark,
    maintenance fee, warmup and fee debt were all written. Every field stays within its Rust
    width. Preconditions: `now` and the oracle are `u64` (their Rust types). -/
theorem touch_full_WF (M idx now o : Nat) (e : RiskEngine) (h : RiskEngine.WF M e)
    (hn : InU 64 now) (ho : InU 64 o) :
    AllPost (touch_account_full M idx now o) e (RiskEngine.WF M) := by
  unfold touch_account_full
  refine AllPost_liftStep_bind _ _ _ _ h (fun e1 h1 => ?_)
  have w1 := set_slot_WF M e e1 now h hn h1
  refine AllPost_liftStep_bind _ _ _ _ w1 (fun e2 h2 => ?_)
  have w2 := touch_account_WF M e1 e2 idx w1 h2
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_liftStep_bind _ _ _ _ w2 (fun e3 h3 => ?_)
  have w3 := settle_mark_WF M e2 e3 idx o w2 ho h3
  refine AllPost_get_bind _ _ _ ?_
  have rest : ∀ E, RiskEngine.WF M E → AllPost (do
      let _ ← settle_maintenance_fee M idx now o
      liftStep (fun e => settle_warmup_to_capital M e idx)
      modify (fun e => pay_fee_debt_from_capital e idx)
      let e ← get
      if (acct e idx).position_size ≠ 0 then
        if !is_above_maintenance_margin_mtm e (acct e idx) o then
          throwR .Undercollateralized) E (RiskEngine.WF M) := by
    intro E hE
    refine AllPost_bind_post _ _ _ _ (settle_maintenance_WF M idx now o E hE hn) (fun _ E4 w4 => ?_)
    refine AllPost_liftStep_bind _ _ _ _ w4 (fun e5 h5 => ?_)
    have w5 := settle_warmup_WF M E4 e5 idx w4 h5
    have hi : idx < M := by
      unfold settle_warmup_to_capital at h5
      split at h5
      · cases h5
      · rename_i hu; exact is_used_lt (by simpa using hu)
    refine AllPost_modify_bind _ _ _ _ ?_
    have w6 := pay_fee_debt_WF M e5 idx w5 hi
    refine AllPost_get_bind _ _ _ ?_
    repeat' first
      | exact AllPost_pure _ _ _ w6
      | (refine AllPost_throw_bind _ _ _ _ w6)
      | (show AllPost (throwR _) _ _
         intro r e' hx; cases hx; exact w6)
      | (refine AllPost_bind _ _ _ _ (AllPost_throw_bind _ _ _ _ w6) (fun _ _ hx => ?_); cases hx)
      | (show AllPost (if _ then _ else _) _ _
         refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_liftStep_bind _ _ _ _ w3 (fun e4 h4 => ?_)
    exact rest e4 (update_slope_WF M e3 e4 idx w3 h4)
  · exact rest e3 w3

/-- Helper: a successful checked `u128` operation returns a `u128`. -/
theorem chkU128_in {x : Int} {r : Nat} (h : chkU 128 x = some r) : InU 128 r := by
  unfold chkU at h; split at h
  · cases h; unfold InU; omega
  · cases h

/-- Helper: a `u128` open interest keeps the engine well formed. -/
theorem WF_oi (M : Nat) (E : RiskEngine) (v : Nat) (h : RiskEngine.WF M E) (hv : InU 128 v) :
    RiskEngine.WF M { E with total_open_interest := v } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, _, a11⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, hv, a11⟩

/-- Helper: an `i128` net LP position keeps the engine well formed. -/
theorem WF_netlp (M : Nat) (E : RiskEngine) (v : Int) (h : RiskEngine.WF M E) (hv : InI 128 v) :
    RiskEngine.WF M { E with net_lp_pos := v } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, _, a22⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, hv, a22⟩

/-- Helper: a `u128` LP absolute sum keeps the engine well formed. -/
theorem WF_lpsum (M : Nat) (E : RiskEngine) (v : Nat) (h : RiskEngine.WF M E) (hv : InU 128 v) :
    RiskEngine.WF M { E with lp_sum_abs := v } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, _, a23⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, hv, a23⟩

/-- Helper: an `i128` position and a `u64` entry keep the engine well formed. -/
theorem WF_pos_entry (M : Nat) (e : RiskEngine) (idx : Nat) (p : Int) (o : Nat) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) (hp : InI 128 p) (ho : InU 64 o) :
    RiskEngine.WF M (setAcct e idx { acct e idx with position_size := p, entry_price := o }) := by
  apply setAcct_WF _ _ _ _ h
  have ha := acct_WF M e idx h hi
  unfold Account.WF at *
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, _, b10, b11, b12, b13, b14, b15⟩ := ha
  exact ⟨b1, b2, b3, b4, b5, b6, b7, hp, ho, b10, b11, b12, b13, b14, b15⟩

/-- Helper: an `i128` position keeps the engine well formed. -/
theorem WF_pos (M : Nat) (e : RiskEngine) (idx : Nat) (p : Int) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) (hp : InI 128 p) :
    RiskEngine.WF M (setAcct e idx { acct e idx with position_size := p }) := by
  apply setAcct_WF _ _ _ _ h
  have ha := acct_WF M e idx h hi
  unfold Account.WF at *
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, b9, b10, b11, b12, b13, b14, b15⟩ := ha
  exact ⟨b1, b2, b3, b4, b5, b6, b7, hp, b9, b10, b11, b12, b13, b14, b15⟩

/-- Helper: the end of a close keeps the engine well formed in every outcome. -/
theorem closeTail_WF (M idx abs : Nat) (mk : Int) (cap : Nat) (E : RiskEngine)
    (h : RiskEngine.WF M E) (hi : idx < M) :
    AllPost (closeTail M idx abs mk cap) E (RiskEngine.WF M) := by
  unfold closeTail
  refine AllPost_liftStep_bind _ _ _ _ h ?_
  intro e1 h1
  have w1 := settle_warmup_WF M E e1 idx h h1
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  split
  · have w2 := set_pnl_WF M e1 idx 0 w1 (WF_idx M e1 idx w1 hi) (by unfold InI; decide)
    refine AllPost_set_bind _ _ _ _ w2 ?_
    refine AllPost_get_bind _ _ _ ?_
    exact AllPost_pure _ _ _ w2
  · refine AllPost_get_bind _ _ _ ?_
    exact AllPost_pure _ _ _ w1

/-- Helper: the writes of a full close keep the engine well formed in every outcome (open
    interest and LP aggregates are checked, PnL saturates). -/
theorem closeRest_WF (M idx o : Nat) (e : RiskEngine) (pos : Int) (abs cap : Nat) (mk : Int)
    (h : RiskEngine.WF M e) (hi : idx < M) (ho : InU 64 o) :
    AllPost (closeRest M idx o e pos abs cap mk) e (RiskEngine.WF M) := by
  unfold closeRest
  generalize hP : i128_sat_add (acct e idx).pnl mk = P
  have hPin : InI 128 P := by rw [← hP]; exact satI_InI _
  have w1 := set_pnl_WF M e idx P h (WF_idx M e idx h hi) hPin
  have hX := WF_pos_entry M _ idx 0 o w1 (WF_idx M _ idx w1 hi) (by unfold InI; decide) ho
  refine AllPost_set_bind _ _ _ _ hX ?_
  refine AllPost_someOr_bind _ _ _ _ _ hX ?_
  intro oi hoi
  have hY := WF_oi M _ oi hX (chkU128_in hoi)
  refine AllPost_set_bind _ _ _ _ hY ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_someOr_bind _ _ _ _ _ hY ?_
    intro n hn
    have hZ := WF_netlp M _ n hY (chkI_in hn)
    refine AllPost_set_bind _ _ _ _ hZ ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ hZ ?_
    intro sm hsm
    have hW := WF_lpsum M _ sm hZ (chkU128_in hsm)
    refine AllPost_set_bind _ _ _ _ hW ?_
    exact closeTail_WF M idx abs mk cap _ hW hi
  · exact closeTail_WF M idx abs mk cap _ hY hi

/-- `oracle_close_position_core` (`colada.rs:2162`) leaves a well-formed engine in EVERY outcome,
    including the late `Overflow` after the PnL and position writes. Preconditions: `idx <
    MAX_ACCOUNTS`; the oracle is a `u64` (its Rust type). -/
theorem close_core_WF (M idx o : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) (hi : idx < M)
    (ho : InU 64 o) : AllPost (oracle_close_position_core M idx o) e (RiskEngine.WF M) := by
  rw [close_core_split]
  refine AllPost_get_bind _ _ _ ?_
  split
  · exact AllPost_pure _ _ _ h
  · exact closeRest_WF M idx o e _ _ _ _ h hi ho

/-- Helper: `saturating_abs` of an `i128` is at most `i128::MAX`. -/
theorem sat_abs_le (v : Int) (hv : InI 128 v) : (saturating_abs_i128 v).toNat ≤ 2 ^ 127 - 1 := by
  unfold saturating_abs_i128 InI at *
  have h127 : (2 : Int) ^ (128 - 1) = 170141183460469231731687303715884105728 := by rfl
  rw [h127] at hv
  have h2 : (2 : Nat) ^ 127 = 170141183460469231731687303715884105728 := by rfl
  rw [h2]
  split
  · simp [I128_MAX]
  · rename_i hne
    unfold I128_MIN at hne
    have : v ≠ -170141183460469231731687303715884105728 := by simpa using hne
    omega

/-- Helper: the writes of a partial close keep the engine well formed in every outcome; the
    remaining position `±(|pos| − close)` stays an `i128`. -/
theorem sliceRest_WF (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cap : Nat) (mk : Int)
    (h : RiskEngine.WF M e) (hi : idx < M) (hcur : cur ≤ 2 ^ 127 - 1) :
    AllPost (sliceRest M idx o c e pos cur cap mk) e (RiskEngine.WF M) := by
  unfold sliceRest
  generalize hP : i128_sat_add (acct e idx).pnl mk = P
  have hPin : InI 128 P := by rw [← hP]; exact satI_InI _
  have w1 := set_pnl_WF M e idx P h (WF_idx M e idx h hi) hPin
  have hn : u128_sat_sub cur c ≤ cur := by unfold u128_sat_sub satU; split <;> (try split) <;> omega
  have hpin : InI 128 (if pos > 0 then ((u128_sat_sub cur c : Nat) : Int) else -((u128_sat_sub cur c : Nat) : Int)) := by
    have h127 : (2 : Int) ^ (128 - 1) = 170141183460469231731687303715884105728 := by rfl
    have h2 : (2 : Nat) ^ 127 = 170141183460469231731687303715884105728 := by rfl
    rw [h2] at hcur
    unfold InI; rw [h127]; split <;> omega
  have hX := WF_pos M _ idx _ w1 (WF_idx M _ idx w1 hi) hpin
  refine AllPost_set_bind _ _ _ _ hX ?_
  refine AllPost_someOr_bind _ _ _ _ _ hX ?_
  intro oi hoi
  have hY := WF_oi M _ oi hX (chkU128_in hoi)
  refine AllPost_set_bind _ _ _ _ hY ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · show AllPost (someOr _ _ >>= _) _ _
    refine AllPost_someOr_bind _ _ _ _ _ hY ?_
    intro n hn2
    have hnI : InI 128 n := by
      cases hs : i128_checked_sub _ pos with
      | none => rw [hs] at hn2; cases hn2
      | some v => rw [hs] at hn2; exact chkI_in hn2
    have hZ := WF_netlp M _ n hY hnI
    refine AllPost_set_bind _ _ _ _ hZ ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ hZ ?_
    intro sm hsm
    have hW := WF_lpsum M _ sm hZ (chkU128_in hsm)
    refine AllPost_set_bind _ _ _ _ hW ?_
    exact closeTail_WF M idx c mk cap _ hW hi
  · exact closeTail_WF M idx c mk cap _ hY hi

/-- `oracle_close_position_slice_core` (`colada.rs:2056`) leaves a well-formed engine in EVERY
    outcome. Preconditions as for the full close. -/
theorem slice_core_WF (M idx o c : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) (hi : idx < M)
    (ho : InU 64 o) : AllPost (oracle_close_position_slice_core M idx o c) e (RiskEngine.WF M) := by
  rw [slice_core_split]
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  split
  · exact AllPost_pure _ _ _ h
  · split
    · exact close_core_WF M idx o e h hi ho
    · exact sliceRest_WF M idx o c e _ _ _ _ h hi
        (sat_abs_le _ (acct_WF M e idx h (WF_idx M e idx h hi)).2.2.2.2.2.2.2.1)

/-- `charge_liquidation_fee_delta` (`colada.rs:2011`) keeps the engine well formed in every
    outcome. Precondition: `idx < MAX_ACCOUNTS`. -/
theorem charge_fee_WF (M idx t o paid : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) (hi : idx < M) :
    AllPost (charge_liquidation_fee_delta idx t o paid) e (RiskEngine.WF M) := by
  intro r e' hx
  rw [charge_fee_exec] at hx
  cases hf : liquidation_fee_for_abs e t o with
  | none => rw [hf] at hx; cases hx; exact h
  | some raw =>
    rw [hf] at hx
    dsimp only at hx
    split at hx
    · cases hx; exact h
    · split at hx
      · cases hx; exact h
      · cases hx
        apply WF_insurance
        exact set_capital_WF M e idx _ h (WF_idx M e idx h hi) (satU_lt 128 _)

/-- `settle_mark_to_oracle_best_effort` (`colada.rs:2574`) keeps the engine well formed (the
    PnL saturates). Precondition: the oracle is a `u64`. -/
theorem mark_best_effort_WF (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : RiskEngine.WF M e)
    (ho : InU 64 o) (hs : settle_mark_to_oracle_best_effort M e idx o = .ok e') : RiskEngine.WF M e' := by
  unfold settle_mark_to_oracle_best_effort at hs
  split at hs
  · cases hs
  · have hi : idx < M := by omega
    split at hs
    · injection hs with hs; subst hs
      exact WF_entry M e idx o h (WF_idx M e idx h hi) ho
    · split at hs
      · cases hs
      · rename_i _ mark _
        injection hs with hs; subst hs
        have h1 := set_pnl_WF M e idx (i128_sat_add (acct e idx).pnl mark) h (WF_idx M e idx h hi) (satI_InI _)
        exact WF_entry M _ idx o h1 (WF_idx M _ idx h1 hi) ho

/-- The crank's best-effort maintenance fee, lifted to the engine monad, keeps the engine well
    formed in every outcome. Precondition: `now` is a `u64`. -/
theorem fee_best_effortM_WF (M idx now : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) (hn : InU 64 now) :
    AllPost (fee_best_effortM M idx now) e (RiskEngine.WF M) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ (best_effort_maintenance_WF M idx now e e' paid h hn heq)
  · intro r e' hx; cases hx; exact h

/-- `touch_account_for_liquidation` (`colada.rs:1362`) leaves a well-formed engine in every
    outcome. Preconditions: `now` and the oracle are `u64`. -/
theorem touch_liq_WF (M idx now o : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) (hn : InU 64 now)
    (ho : InU 64 o) : AllPost (touch_account_for_liquidation M idx now o) e (RiskEngine.WF M) := by
  unfold touch_account_for_liquidation
  refine AllPost_liftStep_bind _ _ _ _ h ?_
  intro e1 h1
  have w1 := touch_account_WF M e e1 idx h h1
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_liftStep_bind _ _ _ _ w1 ?_
  intro e2 h2
  have w2 := mark_best_effort_WF M e1 e2 idx o w1 ho h2
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => fee_best_effortM_WF M idx now e2 w2 hn)
  refine AllPost_liftStep_bind _ _ _ _ w2 ?_
  intro e3 h3
  exact fee_best_effortM_WF M idx now e3 (update_slope_WF M e2 e3 idx w2 h3) hn

/-- `liquidate_at_oracle` (`colada.rs:2242`) leaves a well-formed engine in EVERY outcome: no
    liquidation, partial close, the `Overflow` fallback to a full close from the partly written
    state, the follow-up full close, both fees, every `Err` and panic. Every field stays within
    its Rust width. The oracle bound comes from the function's own check (`≤ MAX_ORACLE_PRICE`).
    Precondition: `now` is a `u64` (its Rust type). -/
theorem liquidate_WF (M idx now o : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) (hn : InU 64 now) :
    AllPost (liquidate_at_oracle M idx now o) e (RiskEngine.WF M) := by
  unfold liquidate_at_oracle
  refine AllPost_liftStep_bind _ _ _ _ h ?_
  intro e1 h1
  have s1 := set_slot_WF M e e1 now h hn h1
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s1) (fun hc1 => ?_)
  have hi : idx < M := by
    have : ¬ idx ≥ M := fun hh => hc1 (Or.inl hh)
    omega
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_throw_bind _ _ _ _ s1) (fun hc2 => ?_)
  have ho : InU 64 o := by
    unfold InU MAX_ORACLE_PRICE at *
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by rfl
    rw [h64]; omega
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s1) (fun _ => ?_)
  refine AllPost_bind_post _ _ _ _ (touch_liq_WF M idx now o e1 s1 hn ho) ?_
  intro _ e2 s2
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s2) (fun _ => ?_)
  split
  rename_i c full _
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s2) (fun _ => ?_)
  lift_lets
  intro j2 j
  have hj2 : ∀ u a b E4, RiskEngine.WF M E4 → AllPost (j2 u a b) E4 (RiskEngine.WF M) := by
    intro u a b E4 s4
    simp only [j2]
    refine AllPost_modify_bind _ _ _ _ ?_
    refine AllPost_pure _ _ _ ?_
    unfold RiskEngine.WF at *
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, _, a20⟩ := s4
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, by show u64_sat_add _ _ < 2 ^ 64; unfold u64_sat_add; exact satU_lt 64 _, a20⟩
  have hj : ∀ out E', RiskEngine.WF M E' → AllPost (j out) E' (RiskEngine.WF M) := by
    intro outcome E' sE
    simp only [j]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ sE) (fun _ => ?_)
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _ (charge_fee_WF M idx _ o 0 E' sE hi) ?_
    intro fee E3 s3
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E3 s3
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E3 s3
    refine AllPost_bind_post _ _ _ _ (close_core_WF M idx o E3 s3 hi ho) ?_
    intro fb E5 s5
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E5 s5
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _ (charge_fee_WF M idx _ o _ E5 s5 hi) ?_
    intro x E6 s6
    exact hj2 () (u128_sat_add outcome.abs_pos fb.abs_pos) x E6 s6
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_bind_post _ _ _ _ (close_core_WF M idx o e2 s2 hi ho) ?_
    intro out E' sE
    exact hj out E' sE
  · refine AllPost_tryR_bind _ _ _ _ (slice_core_WF M idx o c e2 s2 hi ho) ?_
    intro r E' sE
    split
    · refine AllPost_bind_post _ _ _ _ (AllPost_pure _ _ _ sE) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · refine AllPost_bind_post _ _ _ _ (close_core_WF M idx o E' sE hi ho) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · exact AllPost_throw_bind _ _ _ _ sE

/-- Helper: reading an account yields an account of the slab (or panics). -/
theorem AllPost_accountAt_bind {β : Type} (idx : Nat) (f : Account → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (he : Q E) (h : ∀ a, a ∈ E.accounts → AllPost (f a) E Q) :
    AllPost (accountAt idx >>= f) E Q := by
  intro r e' hx
  unfold accountAt at hx
  rw [exec_bind, exec_bind, exec_get] at hx
  dsimp only at hx
  cases hg : E.accounts[idx]? with
  | none => rw [hg] at hx; cases hx; exact he
  | some a =>
    rw [hg] at hx
    exact h a (Array.mem_of_getElem? hg) r e' hx

/-- `touch_account_for_force_realize` (`colada.rs:1340`) leaves a well-formed engine in every
    outcome. Preconditions: `now` and the oracle are `u64`. -/
theorem touch_force_WF (M idx now o : Nat) (e : RiskEngine) (h : RiskEngine.WF M e) (hn : InU 64 now)
    (ho : InU 64 o) : AllPost (touch_account_for_force_realize M idx now o) e (RiskEngine.WF M) := by
  unfold touch_account_for_force_realize
  refine AllPost_liftStep_bind _ _ _ _ h ?_
  intro e1 h1
  have w1 := touch_account_WF M e e1 idx h h1
  refine AllPost_liftStep_bind _ _ _ _ w1 ?_
  intro e2 h2
  exact fee_best_effortM_WF M idx now e2 (settle_mark_WF M e1 e2 idx o w1 ho h2) hn

/-- The crank's warmup conversion (`colada.rs:1310`, error ignored) keeps the engine well
    formed. -/
theorem warmup_for_crank_WF (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e) :
    RiskEngine.WF M (settle_warmup_to_capital_for_crank M e idx) := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact settle_warmup_WF M e e' idx h heq
  · exact h

/-- Helper: snapshotting the global funding index on an account keeps the engine well formed. -/
theorem KeeperLocal.WF_funding_index (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hi : idx < e.accounts.size) :
    RiskEngine.WF M (setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 }) := by
  apply setAcct_WF _ _ _ _ h
  have ha := acct_WF M e idx h hi
  unfold Account.WF at *
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, _, b11⟩ := ha
  exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, h.2.2.2.2.1, b11⟩

/-- The dust scan of `garbage_collect_dust` (`colada.rs:1578–1634`) leaves a well-formed engine in
    every outcome. Precondition: `MAX_ACCOUNTS > 0`. -/
theorem KeeperLocal.gc_scan_WF (M start : Nat) (hM : 0 < M) (l : List Nat) :
    ∀ (acc : List Nat) (e : RiskEngine), RiskEngine.WF M e →
      AllPost (gc_scan M start l acc) e (RiskEngine.WF M) := by
  induction l with
  | nil => intro acc e hc; exact AllPost_pure _ _ _ hc
  | cons offset rest ih =>
    intro acc e hc
    have hi : (start + offset) &&& ACCOUNT_IDX_MASK M < M := mask_lt _ _ hM
    simp only [gc_scan]
    split
    · exact AllPost_pure _ _ _ hc
    refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ hc) ?_
    intro w E1 h1
    split
    · exact ih _ _ h1
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ h1) ?_
    intro a E2 h2
    split
    · exact ih _ _ h2
    refine AllPost_get_bind _ _ _ ?_
    have tail : ∀ E4, RiskEngine.WF M E4 → AllPost (do
        let a ← accountAt ((start + offset) &&& ACCOUNT_IDX_MASK M)
        if (!isDust a) = true then gc_scan M start rest acc
        else do
          let e ← get
          if (acct e ((start + offset) &&& ACCOUNT_IDX_MASK M)).funding_index ≠ e.funding_index_qpb_e6 then
            set (setAcct e ((start + offset) &&& ACCOUNT_IDX_MASK M)
              { acct e ((start + offset) &&& ACCOUNT_IDX_MASK M) with funding_index := e.funding_index_qpb_e6 })
          let e ← get
          if (acct e ((start + offset) &&& ACCOUNT_IDX_MASK M)).pnl < 0 then
            set (set_pnl e ((start + offset) &&& ACCOUNT_IDX_MASK M) 0)
          gc_scan M start rest (acc ++ [(start + offset) &&& ACCOUNT_IDX_MASK M])) E4 (RiskEngine.WF M) := by
      intro E4 h4
      refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ h4) ?_
      intro a E5 h5
      split
      · exact ih _ _ h5
      refine AllPost_get_bind _ _ _ ?_
      have hpnl : ∀ E6, RiskEngine.WF M E6 → AllPost (do
          let e ← get
          if (acct e ((start + offset) &&& ACCOUNT_IDX_MASK M)).pnl < 0 then
            set (set_pnl e ((start + offset) &&& ACCOUNT_IDX_MASK M) 0)
          gc_scan M start rest (acc ++ [(start + offset) &&& ACCOUNT_IDX_MASK M])) E6 (RiskEngine.WF M) := by
        intro E6 h6
        refine AllPost_get_bind _ _ _ ?_
        split
        · have h7 := set_pnl_WF M E6 _ 0 h6 (WF_idx M E6 _ h6 hi) (by unfold InI; decide)
          refine AllPost_set_bind _ _ _ _ h7 ?_
          exact ih _ _ h7
        · exact ih _ _ h6
      split
      · have h6 := WF_funding_index M E5 _ h5 (WF_idx M E5 _ h5 hi)
        refine AllPost_set_bind _ _ _ _ h6 ?_
        exact hpnl _ h6
      · exact hpnl _ h5
    split
    · rename_i e' p heq
      have hX := best_effort_maintenance_WF M _ _ E2 e' p h2 h2.2.2.2.1 heq
      refine AllPost_set_bind _ _ _ _ hX ?_
      exact tail _ hX
    · exact tail _ h2

/-- Every slot the dust scan selects for freeing is `< MAX_ACCOUNTS` (it is masked). -/
theorem gc_scan_lt (M start : Nat) (hM : 0 < M) (l : List Nat) :
    ∀ (acc : List Nat) (E : RiskEngine), (∀ x ∈ acc, x < M) →
      OkSt (gc_scan M start l acc) E (fun a _ => ∀ x ∈ a, x < M) := by
  induction l with
  | nil => intro acc E hacc; exact OkSt_pure _ _ _ hacc
  | cons offset rest ih =>
    intro acc E hacc
    have happ : ∀ x ∈ acc ++ [(start + offset) &&& ACCOUNT_IDX_MASK M], x < M := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hacc x hx
      · rw [List.mem_singleton.mp hx]; exact mask_lt _ _ hM
    simp only [gc_scan]
    repeat' first
      | exact OkSt_pure _ _ _ hacc
      | exact ih _ _ hacc
      | exact ih _ _ happ
      | (refine OkSt_bind _ _ _ _ ?_; intro _ _ _)
      | split

/-- Helper: the blank account is well formed. -/
theorem KeeperLocal.empty_account_WF : empty_account.WF := by
  unfold Account.WF empty_account
  have hz : ZERO32.WF := by
    unfold Bytes32.WF ZERO32
    refine ⟨Array.size_replicate .., ?_⟩
    intro x hx
    rw [(Array.mem_replicate.mp hx).2]; decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, hz, hz, hz, by decide, by decide⟩

/-- Helper: `Array.modify` with a property-preserving function keeps the property of every element. -/
theorem modify_mem {a : Array Nat} {i : Nat} {f : Nat → Nat} {P : Nat → Prop}
    (ha : ∀ x ∈ a, P x) (hf : ∀ x, P x → P (f x)) : ∀ x ∈ a.modify i f, P x := by
  intro x hx
  rcases Array.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  rw [Array.getElem_modify]
  have hj' : j < a.size := by simpa using hj
  split
  · exact hf _ (ha _ (Array.getElem_mem hj'))
  · exact ha _ (Array.getElem_mem hj')

/-- `free_slot` (`colada.rs:1546`) keeps the engine well formed: the cleared bitmap word stays a
    `u64`, the slot index becomes the `u16` free-list head. Preconditions: `idx < MAX_ACCOUNTS ≤
    2^16`. -/
theorem KeeperLocal.free_slot_WF (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
    (hi : idx < M) (hM : M ≤ 2 ^ 16) : RiskEngine.WF M (free_slot e idx) := by
  have h1 := setAcct_WF M e idx empty_account h empty_account_WF
  unfold free_slot clear_used
  generalize setAcct e idx empty_account = E at h1 ⊢
  dsimp only
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33⟩ := h1
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, ?_, ?_, ?_, a28, ?_, ?_, ?_, a32, a33⟩
  · simp [a25]
  · exact modify_mem (i := idx >>> 6) (f := fun w => w &&& u64_not (u64_bit (idx &&& 63))) a26
      (fun x hx => by unfold InU at *; exact Nat.lt_of_le_of_lt Nat.and_le_left hx)
  · show u16_sat_sub _ _ < 2 ^ 16; unfold u16_sat_sub; exact satU_lt 16 _
  · show idx < 2 ^ 16; omega
  · simp [a30]
  · intro x hx
    rcases Array.mem_or_eq_of_mem_setIfInBounds hx with hx | hx
    · exact a31 x hx
    · rw [hx]; exact a29

/-- Freeing a list of slots below `MAX_ACCOUNTS` keeps the engine well formed. -/
theorem foldl_free_WF (M : Nat) (hM : M ≤ 2 ^ 16) (l : List Nat) :
    ∀ e : RiskEngine, RiskEngine.WF M e → (∀ x ∈ l, x < M) → RiskEngine.WF M (l.foldl free_slot e) := by
  induction l with
  | nil => intro e h _; exact h
  | cons i rest ih =>
    intro e h hl
    rw [List.foldl_cons]
    exact ih _ (free_slot_WF M e i h (hl i (by simp)) hM) (fun x hx => hl x (by simp [hx]))

/-- `garbage_collect_dust` (`colada.rs:1568`) leaves a well-formed engine in every outcome.
    Precondition: `MAX_ACCOUNTS` is a power of two at most `2^16` (`MaxAccountsOk`). -/
theorem gc_WF (M : Nat) (hMk : MaxAccountsOk M) (e : RiskEngine) (h : RiskEngine.WF M e) :
    AllPost (garbage_collect_dust M) e (RiskEngine.WF M) := by
  have hM : 0 < M := by obtain ⟨k, rfl, _⟩ := hMk; exact Nat.two_pow_pos k
  have hM16 : M ≤ 2 ^ 16 := by obtain ⟨k, rfl, hk⟩ := hMk; exact hk
  unfold garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind _ _ _ _ (gc_scan_WF M _ hM _ _ e h) ?_
  intro l E1 hx
  have w1 := gc_scan_WF M _ hM _ _ e h _ _ hx
  have hl := gc_scan_lt M _ hM _ [] e (by simp) l E1 hx
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  apply foldl_free_WF M hM16 l _ _ hl
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, _, a15⟩ := w1
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, ?_, a15⟩
  show usize_as_u16 _ < 2 ^ 16
  unfold usize_as_u16 wrapU
  omega

/-- Helper: a successful `self.accounts[idx]` proves `idx` is a slot. -/
theorem AllPost_accountAt_bind_lt {β : Type} (idx : Nat) (f : Account → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (he : Q E) (h : ∀ a, idx < E.accounts.size → AllPost (f a) E Q) :
    AllPost (accountAt idx >>= f) E Q := by
  intro r e' hx
  unfold accountAt at hx
  rw [exec_bind, exec_bind, exec_get] at hx
  dsimp only at hx
  cases hg : E.accounts[idx]? with
  | none => rw [hg] at hx; cases hx; exact he
  | some a =>
    rw [hg] at hx
    have hlt : idx < E.accounts.size := by
      rcases Array.getElem?_eq_some_iff.mp hg with ⟨hlt, _⟩; exact hlt
    exact h a hlt r e' hx

/-- One crank visit (`colada.rs:1773–1858`) leaves a well-formed engine in every outcome:
    every swallowed error, liquidation, dust force-close, force-realize, the lifetime counters and
    the LP sweep maximum stay within their widths. The closes run only after `self.accounts[idx]`
    succeeded, so the slot is real. Preconditions: `now` and the oracle are `u64` (the crank
    validates the oracle). -/
theorem crank_visit_WF (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (e : RiskEngine)
    (h : RiskEngine.WF M e) (hn : InU 64 now) (ho : InU 64 o) :
    AllPost (crank_visit M idx now o fra s) e (RiskEngine.WF M) := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, RiskEngine.WF M E → AllPost (j2 u s) E (RiskEngine.WF M) := by
    intro u s E sE
    simp only [j2]
    refine AllPost_accountAt_bind _ _ _ _ sE ?_
    intro a ha
    have aW : a.WF := sE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a ha
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ sE)
    refine AllPost_modify_bind _ _ _ _ ?_
    refine AllPost_pure _ _ _ ?_
    have hp : InI 128 a.position_size := aW.2.2.2.2.2.2.2.1
    have hab : InU 128 (i128_unsigned_abs a.position_size) := by
      unfold i128_unsigned_abs InU InI at *
      have h127 : (2 : Int) ^ (128 - 1) = 170141183460469231731687303715884105728 := by rfl
      have h128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by rfl
      rw [h127] at hp; rw [h128]; omega
    unfold RiskEngine.WF at *
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24x, a25⟩ := sE
    refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, ?_, a25⟩
    show max _ _ < 2 ^ 128
    unfold InU at a24x hab
    omega
  clear_value j2
  have hj3 : ∀ u s E, RiskEngine.WF M E → AllPost (j3 u s) E (RiskEngine.WF M) := by
    intro u s E sE
    simp only [j3]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_accountAt_bind_lt idx _ E _ sE ?_
    intro a hlt
    have hi : idx < M := by rw [← WF_size M E sE]; exact hlt
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_tryR_bind _ _ _ _ (touch_force_WF M idx now o E sE hn ho) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _ (close_core_WF M idx o E2 s2 hi ho) ?_
      intro r3 E3 s3
      split
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        refine AllPost_modify_bind _ _ _ _ ?_
        refine hj2 _ _ _ ?_
        unfold RiskEngine.WF at *
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, _, a21⟩ := s4
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, by show u64_sat_add _ _ < 2 ^ 64; unfold u64_sat_add; exact satU_lt 64 _, a21⟩
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        exact hj2 _ _ _ s4
    · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E2 _ s2) ?_
      intro n E4 s4
      exact hj2 _ _ _ s4
  clear_value j3
  lift_lets
  intro j4
  have hj4 : ∀ u s E, RiskEngine.WF M E → AllPost (j4 u s) E (RiskEngine.WF M) := by
    intro u s E sE
    simp only [j4]
    refine AllPost_accountAt_bind_lt idx _ E _ sE ?_
    intro a hlt
    have hi : idx < M := by rw [← WF_size M E sE]; exact hlt
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ sE)
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ sE)
    refine AllPost_tryR_bind _ _ _ _ (touch_liq_WF M idx now o E sE hn ho) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _ (close_core_WF M idx o E2 s2 hi ho) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    refine hj3 _ _ _ ?_
    unfold RiskEngine.WF at *
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, _, a21⟩ := s3
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, by show u64_sat_add _ _ < 2 ^ 64; unfold u64_sat_add; exact satU_lt 64 _, a21⟩
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _ (fee_best_effortM_WF M idx now e h hn) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => touch_account_WF M E1 e2 idx s1 h2)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have s3 := warmup_for_crank_WF M E2 idx s2
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3) ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _ (liquidate_WF M idx now o E4 s4 hn) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6

/-- The crank loop (`colada.rs:1765–1876`) leaves a well-formed engine in every outcome, for any
    fuel and any starting cursor. Preconditions: `now` and the oracle are `u64`. -/
theorem crank_loop_WF (M now o : Nat) (fra : Bool) (hn : InU 64 now) (ho : InU 64 o) :
    ∀ fuel (s : CrankLoop) (E : RiskEngine), RiskEngine.WF M E →
      AllPost (crank_loop M now o fra fuel s) E (RiskEngine.WF M) := by
  intro fuel
  induction fuel with
  | zero => intro s E hE; exact AllPost_pure _ _ _ hE
  | succ fuel ih =>
    intro s E hE
    simp only [crank_loop]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ hE) (fun _ => ?_)
    refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ E _ hE) ?_
    intro w E1 s1
    have hrest : ∀ (i : Nat) (s2 : CrankLoop) E2, RiskEngine.WF M E2 →
        AllPost (do
          let __do_lift ← get
          if (i + 1) &&& ACCOUNT_IDX_MASK M = __do_lift.sweep_start_idx ∧ s2.slots_scanned > 0 then
            pure { s2 with idx := (i + 1) &&& ACCOUNT_IDX_MASK M, sweep_complete := true }
          else crank_loop M now o fra fuel { s2 with idx := (i + 1) &&& ACCOUNT_IDX_MASK M })
          E2 (RiskEngine.WF M) := by
      intro i s2 E2 h2
      refine AllPost_get_bind _ _ _ ?_
      show AllPost (if _ then _ else _) _ _
      refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h2) (fun _ => ?_)
      exact ih _ _ h2
    split
    · refine AllPost_bind_post _ _ _ _ (crank_visit_WF M s.idx now o fra _ E1 s1 hn ho) ?_
      intro s2 E2 h2
      exact hrest s.idx s2 E2 h2
    · exact hrest s.idx { s with slots_scanned := s.slots_scanned + 1 } E1 s1

/-- Helper. -/
theorem AllPost_modify_bind_Q {β : Type} (g : RiskEngine → RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (hg : Q (g E)) (h : Q (g E) → AllPost (f ()) (g E) Q) :
    AllPost (modify g >>= f) E Q := AllPost_modify_bind _ _ _ _ (h hg)

/-- Helper. -/
theorem AllPost_set_bind_Q {β : Type} (x : RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (hx : Q x) (h : Q x → AllPost (f ()) x Q) :
    AllPost (set x >>= f) E Q := AllPost_set_bind _ _ _ _ hx (h hx)

/-- Helper: the `as u16` cursor write keeps the engine well formed. -/
theorem WF_cursor_set (M : Nat) (E : RiskEngine) (v : Nat) (h : RiskEngine.WF M E) :
    RiskEngine.WF M { E with crank_cursor := usize_as_u16 v } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, _, a18⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, ?_, a18⟩
  show usize_as_u16 v < 2 ^ 16
  unfold usize_as_u16 wrapU; omega

/-- Helper: closing a sweep (completion slot, new sweep start, LP maximum) keeps the engine well
    formed. -/
theorem WF_sweep_done (M : Nat) (E : RiskEngine) (now : Nat) (hn : InU 64 now) (h : RiskEngine.WF M E) :
    RiskEngine.WF M { E with last_full_sweep_completed_slot := now, sweep_start_idx := E.crank_cursor, lp_max_abs := E.lp_max_abs_sweep } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, _, a17, _, a19, a20, a21, a22, _, a24, a25⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, hn, a17, a17, a19, a20, a21, a22, a24, a24, a25⟩

/-- Helper: opening a sweep keeps the engine well formed. -/
theorem WF_sweep_start (M : Nat) (E : RiskEngine) (now : Nat) (hn : InU 64 now) (h : RiskEngine.WF M E) :
    RiskEngine.WF M { E with last_full_sweep_start_slot := now, lp_max_abs_sweep := 0 } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, a16, a17, a18, a19, a20, a21, a22, a23, _, a25⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hn, a16, a17, a18, a19, a20, a21, a22, a23, by unfold InU; exact Nat.two_pow_pos 128, a25⟩

/-- Helper: stamping a `u64` crank slot keeps the engine well formed. -/
theorem WF_last_crank (M : Nat) (E : RiskEngine) (now : Nat) (hn : InU 64 now) (h : RiskEngine.WF M E) :
    RiskEngine.WF M { E with last_crank_slot := now } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, a9⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, hn, a9⟩

set_option hygiene false in
macro "kw_step" : tactic => `(tactic| first
  | (with_reducible refine AllPost_throw_bind _ _ _ _ (by assumption))
  | (with_reducible refine AllPost_pure _ _ _ (by assumption))
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_get_bind _ _ _ ?_)
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     first | exact WF_cursor_set _ _ _ (by assumption) | exact WF_sweep_done _ _ _ hn (by assumption))
  | (with_reducible refine AllPost_set_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     first | exact WF_sweep_start _ _ _ hn (by assumption) | exact WF_last_crank _ _ _ hn (by assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := set_slot_WF _ _ _ _ (by assumption) hn h1
      | have := accrue_funding_WF _ _ _ _ _ (by assumption) hn h1
      | have := set_funding_rate_WF _ _ _ _ (by assumption) hr h1)
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ (fee_best_effortM_WF _ _ _ _ (by assumption) hn) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (crank_loop_WF _ _ _ _ hn ho _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (gc_WF _ hMk _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_pure _ _ _ (by assumption)) (fun _ _ _ => ?_)))

/-- `keeper_crank` (`colada.rs:1703`) leaves a well-formed engine (every field within its Rust
    width, slab and bitmap sizes intact) in EVERY outcome: `Ok`, the early `Overflow` /
    `Unauthorized`, a funding error, and a panic anywhere in the loop or garbage collection.
    Preconditions: `MaxAccountsOk M` (the compile-time `MAX_ACCOUNTS` assertion); `now` is a `u64`
    and the rate an `i64` (their Rust types). The oracle bound comes from the crank's own check. -/
theorem keeper_crank_WF (M caller now o : Nat) (rate : Int) (ap : Bool) (hMk : MaxAccountsOk M)
    (e : RiskEngine) (h : RiskEngine.WF M e) (hn : InU 64 now) (hr : InI 64 rate) :
    AllPost (keeper_crank M caller now o rate ap) e (RiskEngine.WF M) := by
  unfold keeper_crank
  simp only
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_throw_bind _ _ _ _ h) (fun hc => ?_)
  have ho : InU 64 o := by
    unfold InU MAX_ORACLE_PRICE at *
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by rfl
    rw [h64]; omega
  repeat' kw_step

macro "vpure" : tactic => `(tactic| (repeat' (first | (split at *) | (cases ‹Except.ok _ = Except.ok _›; rfl) | (injection ‹Except.ok _ = Except.ok _› with hh; subst hh; rfl) | (cases ‹Except.error _ = Except.ok _›) | rfl)))

/-- Helper: the clock write never touches the vault. -/
theorem v_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.vault = e.vault := by unfold set_current_slot_monotonic at h; vpure

/-- Helper: funding accrual never touches the vault. -/
theorem v_accrue (e e' : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e') :
    e'.vault = e.vault := congrArg Prod.fst (accrue_funding_money e e' now o h)

/-- Helper: storing the funding rate never touches the vault. -/
theorem v_rate (e e' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e') :
    e'.vault = e.vault := by unfold set_funding_rate_for_next_interval at h; vpure

/-- Helper: funding settlement never touches the vault. -/
theorem v_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.vault = e.vault := congrArg Prod.fst (touch_account_money M e e' idx h)

/-- Helper: mark settlement never touches the vault. -/
theorem v_mark (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : settle_mark_to_oracle M e idx o = .ok e') :
    e'.vault = e.vault := congrArg Prod.fst (settle_mark_to_oracle_money M e e' idx o h)

/-- Helper: the warmup slope update never touches the vault. -/
theorem v_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.vault = e.vault := congrArg Prod.fst (update_warmup_slope_money M e e' idx h)

/-- Helper: best-effort mark settlement never touches the vault. -/
theorem v_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : e'.vault = e.vault := by
  unfold settle_mark_to_oracle_best_effort at h; vpure

/-- Helper: paying fee debt from capital never touches the vault. -/
theorem v_pay_fee (e : RiskEngine) (idx : Nat) : (pay_fee_debt_from_capital e idx).vault = e.vault := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split <;> rfl
  · rfl

/-- Helper: the loss half of warmup settlement never touches the vault. -/
theorem v_warmLoss (e : RiskEngine) (idx : Nat) : (warmLoss e idx).vault = e.vault := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

/-- `settle_warmup_to_capital` (`colada.rs:3490`) never touches the vault. -/
theorem v_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : settle_warmup_to_capital M e idx = .ok e') :
    e'.vault = e.vault := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [← v_warmLoss e idx]
    generalize warmLoss e idx = E at h
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      rw [vault_setAcct, vault_setAcct]
      split
      · split <;> (rw [v_pay_fee]; rfl)
      · rfl
    · rw [if_neg hpos] at h
      injection h with h; subst h; rfl

/-- Helper: the maintenance-fee charge never touches the vault. -/
theorem v_charge_maint (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.vault = e.vault := by
  unfold charge_maintenance; dsimp only; split <;> rfl

/-- Helper: the crank maintenance charge never touches the vault. -/
theorem v_best_effort (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) : e'.vault = e.vault := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact v_charge_maint e idx now _

/-- Helper: the crank warmup conversion never touches the vault. -/
theorem v_warmup_crank (M : Nat) (e : RiskEngine) (idx : Nat) :
    (settle_warmup_to_capital_for_crank M e idx).vault = e.vault := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact v_warmup M e e' idx heq
  · rfl

/-- Helper: freeing dust slots never touches the vault. -/
theorem v_foldl_free (l : List Nat) : ∀ e : RiskEngine, (l.foldl free_slot e).vault = e.vault := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

set_option hygiene false in
macro "kv_step" : tactic => `(tactic| first
  | (with_reducible refine AllPost_throw_bind _ _ _ _ (by assumption))
  | (with_reducible refine AllPost_pure _ _ _ (by assumption))
  | (with_reducible show AllPost (throwR _) _ _
     intro r e' hx; cases hx; assumption)
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_get_bind _ _ _ ?_)
  | (with_reducible refine AllPost_set_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     assumption)
  | (with_reducible refine AllPost_set _ _ _ ?_
     assumption)
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     first
      | assumption
      | (rw [v_warmup_crank]; assumption)
      | (rw [v_pay_fee]; assumption)
      | (rw [v_foldl_free]; assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := (v_set_slot _ _ _ h1).trans (by assumption)
      | have := (v_accrue _ _ _ _ h1).trans (by assumption)
      | have := (v_rate _ _ _ h1).trans (by assumption)
      | have := (v_touch _ _ _ _ h1).trans (by assumption)
      | have := (v_mark _ _ _ _ _ h1).trans (by assumption)
      | have := (v_mark_be _ _ _ _ _ h1).trans (by assumption)
      | have := (v_slope _ _ _ _ h1).trans (by assumption)
      | have := (v_warmup _ _ _ _ h1).trans (by assumption))
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_V _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_V _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_liftStep _ _ _ (by assumption) (fun e1 h1 => (v_touch _ _ _ _ h1).trans (by assumption)))
  | (with_reducible refine AllPost_bind_post _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_V _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_V _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact charge_fee_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact crank_visit_V _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact crank_loop_V _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact gc_V _ _ _ (by assumption)
      | with_reducible exact gc_scan_V _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_pure _ _ _ (by assumption))
  | with_reducible exact fee_V _ _ _ _ _ (by assumption)
  | with_reducible exact close_core_V _ _ _ _ _ (by assumption)
  | with_reducible exact crank_loop_V _ _ _ _ _ _ _ _ (by assumption)
  | with_reducible exact gc_scan_V _ _ _ _ _ _ (by assumption)
  | split)

/-- The crank best-effort fee leaves the vault unchanged in every outcome. -/
theorem fee_V (M idx now V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e'.vault = V) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ ((v_best_effort M E e' idx now paid heq).trans h)
  · intro r e' hx; cases hx; exact h

/-- `touch_account_for_liquidation` leaves the vault unchanged in every outcome. -/
theorem touch_liq_V (M idx now o V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (touch_account_for_liquidation M idx now o) E (fun e' => e'.vault = V) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' kv_step

/-- `touch_account_for_force_realize` leaves the vault unchanged in every outcome. -/
theorem touch_force_V (M idx now o V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (touch_account_for_force_realize M idx now o) E (fun e' => e'.vault = V) := by
  unfold touch_account_for_force_realize
  repeat' kv_step

/-- `oracle_close_position_core` leaves the vault unchanged in every outcome. No precondition. -/
theorem close_core_V (M idx o V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (oracle_close_position_core M idx o) E (fun e' => e'.vault = V) := by
  unfold oracle_close_position_core
  simp only
  repeat' kv_step

/-- `oracle_close_position_slice_core` leaves the vault unchanged in every outcome. -/
theorem slice_core_V (M idx o c V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (oracle_close_position_slice_core M idx o c) E (fun e' => e'.vault = V) := by
  unfold oracle_close_position_slice_core
  simp only
  repeat' kv_step

/-- `charge_liquidation_fee_delta` leaves the vault unchanged in every outcome. -/
theorem charge_fee_V (idx t o paid V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (fun e' => e'.vault = V) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' kv_step

/-- `liquidate_at_oracle` (`colada.rs:2242`) leaves the vault unchanged in every outcome, with no
    precondition at all. -/
theorem liquidate_V (M idx now o V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (liquidate_at_oracle M idx now o) E (fun e' => e'.vault = V) := by
  unfold liquidate_at_oracle
  simp only
  repeat' kv_step

/-- One crank visit leaves the vault unchanged in every outcome. No precondition. -/
theorem crank_visit_V (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (V : Nat) (e : RiskEngine)
    (h : e.vault = V) : AllPost (crank_visit M idx now o fra s) e (fun e' => e'.vault = V) := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, E.vault = V → AllPost (j2 u s) E (fun e' => e'.vault = V) := by
    intro u s E sE
    simp only [j2]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E' sE'
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ sE')
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ sE'
  clear_value j2
  have hj3 : ∀ u s E, E.vault = V → AllPost (j3 u s) E (fun e' => e'.vault = V) := by
    intro u s E sE
    simp only [j3]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_force_V M idx now o V E1 s1) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _ (close_core_V M idx o V E2 s2) ?_
      intro r3 E3 s3
      split
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        refine AllPost_modify_bind _ _ _ _ ?_
        exact hj2 _ _ _ s4
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        exact hj2 _ _ _ s4
    · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E2 _ s2) ?_
      intro n E4 s4
      exact hj2 _ _ _ s4
  clear_value j3
  lift_lets
  intro j4
  have hj4 : ∀ u s E, E.vault = V → AllPost (j4 u s) E (fun e' => e'.vault = V) := by
    intro u s E sE
    simp only [j4]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_liq_V M idx now o V E1 s1) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _ (close_core_V M idx o V E2 s2) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ s3
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _ (fee_V M idx now V e h) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => (v_touch M E1 e2 idx h2).trans s1)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have s3 : (settle_warmup_to_capital_for_crank M E2 idx).vault = V := (v_warmup_crank M E2 idx).trans s2
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3) ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _ (liquidate_V M idx now o V E4 s4) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6

/-- The crank loop leaves the vault unchanged in every outcome, for any fuel. -/
theorem crank_loop_V (M now o : Nat) (fra : Bool) (fuel : Nat) :
    ∀ (s : CrankLoop) (V : Nat) (E : RiskEngine), E.vault = V →
      AllPost (crank_loop M now o fra fuel s) E (fun e' => e'.vault = V) := by
  induction fuel with
  | zero => intro s V E h; exact AllPost_pure _ _ _ h
  | succ fuel ih =>
    intro s V E h
    simp only [crank_loop]
    repeat' (first | exact ih _ _ _ (by assumption) | kv_step)

/-- The dust scan leaves the vault unchanged in every outcome. -/
theorem gc_scan_V (M start : Nat) (l : List Nat) :
    ∀ (acc : List Nat) (V : Nat) (E : RiskEngine), E.vault = V →
      AllPost (gc_scan M start l acc) E (fun e' => e'.vault = V) := by
  induction l with
  | nil => intro acc V E h; exact AllPost_pure _ _ _ h
  | cons offset rest ih =>
    intro acc V E h
    simp only [gc_scan]
    repeat' (first
      | exact ih _ _ _ (by assumption)
      | (with_reducible refine AllPost_get_bind _ _ _ ?_
         split
         · rename_i e' p heq
           exact AllPost_set_bind_Q _ _ _ _ ((v_best_effort _ _ _ _ _ _ heq).trans (by assumption)) (fun _ => by
             repeat' (first | exact ih _ _ _ (by assumption) | kv_step))
         · repeat' (first | exact ih _ _ _ (by assumption) | kv_step))
      | kv_step)

/-- `garbage_collect_dust` (`colada.rs:1568`) leaves the vault unchanged in every outcome. -/
theorem gc_V (M V : Nat) (E : RiskEngine) (h : E.vault = V) :
    AllPost (garbage_collect_dust M) E (fun e' => e'.vault = V) := by
  unfold garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind_post _ _ _ _ (gc_scan_V M _ _ _ V E h) ?_
  intro l E1 h1
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  rw [v_foldl_free]; exact h1

/-- `keeper_crank` (`colada.rs:1703`) never changes the vault, in EVERY outcome (`Ok`, every
    error and panic), with no precondition: whatever the caller, oracle and rate, the
    permissionless crank cannot change the vault balance. -/
theorem keeper_crank_V (M caller now o : Nat) (rate : Int) (ap : Bool) (E : RiskEngine) :
    AllPost (keeper_crank M caller now o rate ap) E (fun e' => e'.vault = E.vault) := by
  generalize hV : E.vault = V
  have h : E.vault = V := hV
  unfold keeper_crank
  simp only
  repeat' kv_step

end ColadaEngine.Percolator
