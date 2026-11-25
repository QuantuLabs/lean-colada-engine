/-
  Proofs about the keeper crank, liquidation, warmup and funding specifications
  (`ColadaEngine/Percolator/{Crank,Liquidation,Warmup,Funding}.lean`). Every statement is about
  the executable definitions the differential test runs.
-/
import ColadaEngine.Percolator.Crank

namespace ColadaEngine.Percolator

open Local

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
theorem i128_checked_add_some {a b r : Int} (h : i128_checked_add a b = some r) : r = a + b :=
  (chkI_some h).1
/-- Helper. -/
theorem i128_checked_sub_some {a b r : Int} (h : i128_checked_sub a b = some r) : r = a - b :=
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
theorem setAcct_size (e : RiskEngine) (idx : Nat) (a : Account) :
    (setAcct e idx a).accounts.size = e.accounts.size := by simp [setAcct]

/-- Helper. -/
theorem acct_setAcct_same (e : RiskEngine) (idx : Nat) (a : Account) (h : idx < e.accounts.size) :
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
theorem mul_u128_le (a b : Nat) : mul_u128 a b ≤ a * b := by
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
theorem acct_WF (M : Nat) (e : RiskEngine) (idx : Nat) (h : RiskEngine.WF M e)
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
theorem set_pnl_WF (M : Nat) (e : RiskEngine) (idx : Nat) (p : Int)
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
theorem is_used_lt {M : Nat} {e : RiskEngine} {idx : Nat} (h : is_used M e idx = true) : idx < M := by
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

end ColadaEngine.Percolator
