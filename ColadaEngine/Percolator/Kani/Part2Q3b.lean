/-
  `percolator/tests/kani.rs` harness 87 (`proof_settle_warmup_preserves_inv`, kani.rs:4325), the
  per-account part of `canonical_inv`, for every state and value, about `settle_warmup_to_capital`
  (`Trading.lean`, `colada.rs:3490`) and the `Local` account primitives it calls (`Utilities.lean`).
  Helpers live in `ColadaEngine.Percolator.Q3` to stay clear of the sibling proof files.
-/
import ColadaEngine.Percolator.Kani.Part2Q3

namespace ColadaEngine.Percolator.Q3
open ColadaEngine.Percolator ColadaEngine.Percolator.Local

theorem modAcc_acc (e : RiskEngine) (i : Nat) (f : Account → Account) (j : Nat)
    (hi : i < e.accounts.size) :
    acc (modAcc e i f) j = if j = i then f (acc e i) else acc e j := by
  unfold modAcc setAcc acc
  simp only [Array.getElem?_setIfInBounds]
  by_cases h : j = i
  · subst h; simp [hi]
  · have : ¬ i = j := fun h' => h h'.symm
    simp [h, this]

theorem modAcc_used (e : RiskEngine) (i : Nat) (f : Account → Account) :
    (modAcc e i f).used = e.used := rfl

theorem modAcc_size (e : RiskEngine) (i : Nat) (f : Account → Account) :
    (modAcc e i f).accounts.size = e.accounts.size := Array.size_setIfInBounds

/-- What a step may do to the slab: keep `used` and the length, leave every other slot alone,
    and keep slot `i`'s reserve, position and warmup slope; its PnL may move. -/
def KeepsOthers (e e' : RiskEngine) (i : Nat) : Prop :=
  e'.used = e.used ∧ e'.accounts.size = e.accounts.size ∧ (∀ j, j ≠ i → acc e' j = acc e j) ∧
  (acc e' i).reserved_pnl = (acc e i).reserved_pnl ∧
  (acc e' i).position_size = (acc e i).position_size

theorem KeepsOthers.refl (e : RiskEngine) (i : Nat) : KeepsOthers e e i :=
  ⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩

theorem KeepsOthers.trans {e1 e2 e3 : RiskEngine} {i : Nat} (a : KeepsOthers e1 e2 i)
    (b : KeepsOthers e2 e3 i) : KeepsOthers e1 e3 i :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, fun j hj => (b.2.2.1 j hj).trans (a.2.2.1 j hj),
   b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩

theorem modAcc_keeps {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hi : i < e.accounts.size) (hr : ∀ a, (f a).reserved_pnl = a.reserved_pnl)
    (hp : ∀ a, (f a).position_size = a.position_size) : KeepsOthers e (modAcc e i f) i := by
  refine ⟨rfl, modAcc_size e i f, fun j hj => ?_, ?_, ?_⟩
  · rw [modAcc_acc e i f j hi, if_neg hj]
  · rw [modAcc_acc e i f i hi, if_pos rfl, hr]
  · rw [modAcc_acc e i f i hi, if_pos rfl, hp]

theorem set_pnl_keeps {e : RiskEngine} {i : Nat} {p : Int} (hi : i < e.accounts.size) :
    KeepsOthers e (Local.set_pnl e i p) i :=
  modAcc_keeps (e := { e with pnl_pos_tot := _ }) hi (fun _ => rfl) (fun _ => rfl)

theorem set_pnl_acc {e : RiskEngine} {i : Nat} {p : Int} (hi : i < e.accounts.size) :
    (acc (Local.set_pnl e i p) i).pnl = p := by
  unfold Local.set_pnl; dsimp only
  rw [modAcc_acc _ i _ i (by exact hi), if_pos rfl]

theorem set_capital_keeps {e : RiskEngine} {i c : Nat} (hi : i < e.accounts.size) :
    KeepsOthers e (Local.set_capital e i c) i :=
  modAcc_keeps (e := { e with c_tot := _ }) hi (fun _ => rfl) (fun _ => rfl)

theorem set_capital_pnl {e : RiskEngine} {i c : Nat} (hi : i < e.accounts.size) :
    (acc (Local.set_capital e i c) i).pnl = (acc e i).pnl ∧
    (acc (Local.set_capital e i c) i).warmup_slope_per_step = (acc e i).warmup_slope_per_step := by
  unfold Local.set_capital; dsimp only
  rw [modAcc_acc _ i _ i (by exact hi), if_pos rfl]; exact ⟨rfl, rfl⟩


theorem creditInsurance_acc (e : RiskEngine) (p j : Nat) : acc (creditInsurance e p) j = acc e j := rfl

/-- `KeepsOthers` plus slot `i`'s PnL and slope unchanged. -/
def KeepsPnl (e e' : RiskEngine) (i : Nat) : Prop :=
  KeepsOthers e e' i ∧ (acc e' i).pnl = (acc e i).pnl ∧
    (acc e' i).warmup_slope_per_step = (acc e i).warmup_slope_per_step

theorem KeepsPnl.trans {e1 e2 e3 : RiskEngine} {i : Nat} (a : KeepsPnl e1 e2 i) (b : KeepsPnl e2 e3 i) :
    KeepsPnl e1 e3 i :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

theorem set_capital_keepsPnl {e : RiskEngine} {i c : Nat} (hi : i < e.accounts.size) :
    KeepsPnl e (Local.set_capital e i c) i :=
  ⟨set_capital_keeps hi, (set_capital_pnl hi).1, (set_capital_pnl hi).2⟩

theorem modAcc_keepsPnl {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hi : i < e.accounts.size) (hr : ∀ a, (f a).reserved_pnl = a.reserved_pnl)
    (hp : ∀ a, (f a).position_size = a.position_size) (hq : ∀ a, (f a).pnl = a.pnl)
    (hs : ∀ a, (f a).warmup_slope_per_step = a.warmup_slope_per_step) :
    KeepsPnl e (modAcc e i f) i := by
  refine ⟨modAcc_keeps hi hr hp, ?_, ?_⟩
  · rw [modAcc_acc e i f i hi, if_pos rfl, hq]
  · rw [modAcc_acc e i f i hi, if_pos rfl, hs]

theorem creditInsurance_keepsPnl (e : RiskEngine) (i p : Nat) : KeepsPnl e (creditInsurance e p) i :=
  ⟨⟨rfl, rfl, fun _ _ => rfl, rfl, rfl⟩, rfl, rfl⟩

theorem pay_fee_debt_keepsPnl {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size) :
    KeepsPnl e (Local.pay_fee_debt_from_capital e i) i := by
  unfold Local.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · have h1 := set_capital_keepsPnl (c := u128_sat_sub (acc e i).capital
        (min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital)) hi
      have hs1 : i < (Local.set_capital e i (u128_sat_sub (acc e i).capital
        (min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital))).accounts.size := by
        rw [h1.1.2.1]; exact hi
      exact h1.trans ((creditInsurance_keepsPnl _ i _).trans
        (modAcc_keepsPnl hs1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)))
    · exact ⟨KeepsOthers.refl e i, rfl, rfl⟩
  · exact ⟨KeepsOthers.refl e i, rfl, rfl⟩

/-- After the loss half of `settle_warmup_to_capital` (`colada.rs:3462–3478`) the PnL is never
    negative: the loss is paid from capital or written off. Slope, reserve and position stay. -/
theorem settleLossCore_nonneg_keeps {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size) :
    0 ≤ (acc (settleLossCore e i) i).pnl ∧ KeepsOthers e (settleLossCore e i) i ∧
    (acc (settleLossCore e i) i).warmup_slope_per_step = (acc e i).warmup_slope_per_step ∧
    (0 ≤ (acc e i).pnl → settleLossCore e i = e) := by
  have hl : KeepsOthers e (lossPayStep e i) i ∧
      (acc (lossPayStep e i) i).warmup_slope_per_step = (acc e i).warmup_slope_per_step := by
    unfold lossPayStep; dsimp only
    split
    · have h1 := set_capital_keepsPnl (c := (acc e i).capital -
        min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital) hi
      have hs1 : i < (Local.set_capital e i ((acc e i).capital -
        min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital)).accounts.size := by
        rw [h1.1.2.1]; exact hi
      have h2 := set_pnl_keeps (p := i128_sat_add (acc e i).pnl
        (u128_as_i128 (min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital))) hs1
      refine ⟨h1.1.trans h2, ?_⟩
      rw [← h1.2.2]
      unfold Local.set_pnl; dsimp only
      rw [modAcc_acc _ i _ i (by exact hs1), if_pos rfl]
      rfl
    · exact ⟨KeepsOthers.refl e i, rfl⟩
  have hsl : i < (lossPayStep e i).accounts.size := by rw [hl.1.2.1]; exact hi
  unfold settleLossCore
  split
  · rename_i hneg
    dsimp only
    split
    · refine ⟨?_, hl.1.trans (set_pnl_keeps hsl), ?_, fun h => absurd h (by omega)⟩
      · rw [set_pnl_acc hsl]; omega
      · rw [← hl.2]; unfold Local.set_pnl; dsimp only
        rw [modAcc_acc _ i _ i (by exact hsl), if_pos rfl]
        rfl
    · rename_i hn2
      exact ⟨by omega, hl.1, hl.2, fun h => absurd h (by omega)⟩
  · rename_i hpos
    exact ⟨by omega, KeepsOthers.refl e i, rfl, fun _ => rfl⟩

theorem u128_as_i128_small {x : Nat} (h : x < 2 ^ 127) : u128_as_i128 x = x := by
  unfold u128_as_i128 wrapI wrapU
  have h2 : x < 2 ^ 128 := Nat.lt_trans h (Nat.pow_lt_pow_right (by decide) (by decide))
  have h1 : ((x : Int) % ((2 ^ 128 : Nat) : Int)).toNat = x := by
    rw [← Int.natCast_emod, Nat.mod_eq_of_lt h2, Int.toNat_natCast]
  dsimp only
  rw [h1]
  have : (128 - 1) = 127 := rfl
  rw [this, if_pos h]

theorem availGross_le (a : Account) (h : a.pnl < 2 ^ 127) : availGross a ≤ a.pnl.toNat := by
  unfold availGross
  split
  · have hle : a.pnl.toNat ≤ U128_MAX := by unfold Percolator.U128_MAX; omega
    rw [u128_sat_sub_eq hle]; omega
  · omega

/-- The warmup restart at the end of the profit conversion (`colada.rs:3545–3562`): new start
    slot, new slope `≤` the remaining available profit. -/
theorem warmup_finish_pa {e E1 : RiskEngine} {i cs w : Nat}
    (hk : KeepsOthers e E1 i) (hi : i < E1.accounts.size)
    (hr : ((acc E1 i).reserved_pnl : Int) ≤ (acc E1 i).pnl) (hw : (acc E1 i).pnl < 2 ^ 127)
    (hpos : (acc e i).position_size ≠ I128_MIN) :
    KeepsOthers e (modAcc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i
      fun a => { a with warmup_slope_per_step := (if w > 0 then availGross (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i) / w else availGross (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i)) }) i ∧
    PerAcct (acc (modAcc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i
      fun a => { a with warmup_slope_per_step := (if w > 0 then availGross (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i) / w else availGross (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i)) }) i) := by
  have h2 := modAcc_keepsPnl (f := fun a => { a with warmup_started_at_slot := cs }) hi
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hi2 : i < (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }).accounts.size := by
    rw [modAcc_size]; exact hi
  have h3 := modAcc_keeps (f := fun a => { a with warmup_slope_per_step := (if w > 0 then availGross (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i) / w else availGross (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i)) }) hi2
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨hk.trans (h2.1.trans h3), ?_⟩
  rw [modAcc_acc _ i _ i hi2, if_pos rfl]
  have hp : (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).pnl = (acc E1 i).pnl := h2.2.1
  have hres : (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).reserved_pnl =
      (acc E1 i).reserved_pnl := h2.1.2.2.2.1
  have hps : (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).position_size =
      (acc e i).position_size := h2.1.2.2.2.2.trans hk.2.2.2.2
  have hav := availGross_le (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i) (by rw [hp]; exact hw)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).reserved_pnl ≤
      clamp_pos_i128 (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).pnl
    rw [hp, hres]; unfold clamp_pos_i128; split <;> omega
  · show (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).pnl ≠ I128_MIN
    rw [hp]; unfold I128_MIN; omega
  · show (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).position_size ≠ I128_MIN
    rw [hps]; exact hpos
  · show (if w > 0 then _ else _) ≠ U128_MAX
    rw [hp] at hav
    have hb : (acc E1 i).pnl.toNat < 2 ^ 127 := by omega
    have hU : (2 : Nat) ^ 127 ≤ U128_MAX := by unfold Percolator.U128_MAX; omega
    split
    · have := Nat.div_le_self (availGross (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i)) w
      omega
    · omega

/-- The profit conversion step (`colada.rs:3527–3543`): matured profit `x ≤ pnl − reserved`
    leaves PnL (capital gets the haircut share, fee debt is then swept). -/
theorem convert_step {c : Prop} [Decidable c] {e : RiskEngine} {i x y : Nat}
    (hi : i < e.accounts.size) (hx : x ≤ (acc e i).pnl.toNat - (acc e i).reserved_pnl)
    (hr : ((acc e i).reserved_pnl : Int) ≤ (acc e i).pnl) (hw : (acc e i).pnl < 2 ^ 127) :
    let E1 := if c then Local.pay_fee_debt_from_capital (Local.set_capital (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i (add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y)) i else e
    KeepsOthers e E1 i ∧ i < E1.accounts.size ∧ ((acc E1 i).reserved_pnl : Int) ≤ (acc E1 i).pnl ∧
      (acc E1 i).pnl < 2 ^ 127 := by
  intro E1
  by_cases hc : c
  · have hE : E1 = Local.pay_fee_debt_from_capital (Local.set_capital (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i (add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y)) i := if_pos hc
    rw [hE]
    have hxs : u128_as_i128 x = x := u128_as_i128_small (by omega)
    have h1 := set_pnl_keeps (p := (acc e i).pnl - u128_as_i128 x) hi
    have hp1 := set_pnl_acc (p := (acc e i).pnl - u128_as_i128 x) hi
    have hi1 : i < (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)).accounts.size := by rw [h1.2.1]; exact hi
    have h2 := set_capital_keepsPnl (c := add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y) hi1
    have hi2 := h2.1.2.1.symm ▸ hi1
    have h3 := pay_fee_debt_keepsPnl hi2
    have hk := h1.trans (h2.1.trans h3.1)
    refine ⟨hk, by rw [h3.1.2.1, h2.1.2.1]; exact hi1, ?_, ?_⟩
    · rw [hk.2.2.2.1, h3.2.1, h2.2.1, hp1, hxs]; omega
    · rw [h3.2.1, h2.2.1, hp1, hxs]; omega
  · have hE : E1 = e := if_neg hc
    rw [hE]; exact ⟨KeepsOthers.refl e i, hi, hr, hw⟩

theorem i128_sat_add_lt (a b : Int) : i128_sat_add a b < 2 ^ 127 := by
  unfold i128_sat_add satI
  have h : (2 : Nat) ^ (128 - 1) = 2 ^ 127 := rfl
  split
  · omega
  · split <;> omega

theorem lossPayStep_pnl_lt {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hw : (acc e i).pnl < 2 ^ 127) : (acc (lossPayStep e i) i).pnl < 2 ^ 127 := by
  unfold lossPayStep; dsimp only
  split
  · have h1 := set_capital_keepsPnl (c := (acc e i).capital -
      min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital) hi
    have hs1 : i < (Local.set_capital e i ((acc e i).capital -
      min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital)).accounts.size := by
      rw [h1.1.2.1]; exact hi
    rw [set_pnl_acc hs1]; exact i128_sat_add_lt _ _
  · exact hw

theorem settleLossCore_pnl_lt {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hw : (acc e i).pnl < 2 ^ 127) : (acc (settleLossCore e i) i).pnl < 2 ^ 127 := by
  have hsl : i < (lossPayStep e i).accounts.size := by
    unfold lossPayStep; dsimp only; split
    · rw [(set_pnl_keeps (by rw [(set_capital_keeps (c := (acc e i).capital -
        min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital) hi).2.1]; exact hi)).2.1,
        (set_capital_keeps hi).2.1]; exact hi
    · exact hi
  unfold settleLossCore
  split
  · dsimp only
    split
    · rw [set_pnl_acc hsl]; omega
    · exact lossPayStep_pnl_lt hi hw
  · exact hw

theorem warmupConvertCore_pa {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hpa : PerAcct (acc e i)) (hw : (acc e i).pnl < 2 ^ 127) :
    KeepsOthers e (warmupConvertCore e i) i ∧ PerAcct (acc (warmupConvertCore e i) i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · rename_i hpos
    have hr : ((acc e i).reserved_pnl : Int) ≤ (acc e i).pnl := by
      have := hpa.1; unfold clamp_pos_i128 at this; split at this <;> omega
    have hle : (acc e i).pnl.toNat ≤ U128_MAX := by unfold Percolator.U128_MAX; omega
    refine warmup_finish_pa ?_ ?_ ?_ ?_ hpa.2.2.1
    · exact (convert_step hi (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq (u128_sat_sub_eq hle))) hr hw).1
    · exact (convert_step hi (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq (u128_sat_sub_eq hle))) hr hw).2.1
    · exact (convert_step hi (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq (u128_sat_sub_eq hle))) hr hw).2.2.1
    · exact (convert_step hi (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_eq (u128_sat_sub_eq hle))) hr hw).2.2.2
  · exact ⟨KeepsOthers.refl e i, hpa⟩

theorem settle_warmup_pa {M : Nat} {e e' : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hpa : PerAcct (acc e i)) (hw : (acc e i).pnl < 2 ^ 127)
    (h : settle_warmup_to_capital M e i = .ok e') : KeepsOthers e e' i ∧ PerAcct (acc e' i) := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  cases h
  obtain ⟨hnn, hk1, hsl1, hid⟩ := settleLossCore_nonneg_keeps hi
  by_cases hp0 : 0 ≤ (acc e i).pnl
  · rw [hid hp0]; exact warmupConvertCore_pa hi hpa hw
  · have hres0 : (acc e i).reserved_pnl = 0 := by
      have := hpa.1; unfold clamp_pos_i128 at this; split at this <;> omega
    have hi1 : i < (settleLossCore e i).accounts.size := by rw [hk1.2.1]; exact hi
    have hpa1 : PerAcct (acc (settleLossCore e i) i) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hk1.2.2.2.1, hres0]; exact Nat.zero_le _
      · unfold I128_MIN; omega
      · rw [hk1.2.2.2.2]; exact hpa.2.2.1
      · rw [hsl1]; exact hpa.2.2.2
    have h2 := warmupConvertCore_pa hi1 hpa1 (settleLossCore_pnl_lt hi hw)
    exact ⟨hk1.trans h2.1, h2.2⟩

theorem perAccount_of_keeps {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : PerAccountInv M e)
    (hk : KeepsOthers e e' i) (hpa : PerAcct (acc e' i)) : PerAccountInv M e' := by
  intro j hj
  have hj' : Percolator.is_used M e j = true := by
    unfold Percolator.is_used at hj ⊢; rw [hk.1] at hj; exact hj
  rw [← acc_eq_acct]
  by_cases hji : j = i
  · subst hji; exact hpa
  · rw [hk.2.2.1 j hji]
    have := hinv j hj'
    rw [← acc_eq_acct] at this
    exact this

/-- **Settling warmup never breaks an account's reserve, PnL or slope bounds** (harness 87, the
    per-account part of `canonical_inv`): for every state and value, after a successful
    `settle_warmup_to_capital` every used account still has `reserved_pnl ≤ max(pnl, 0)`, no
    `i128::MIN` PnL or position, and a warmup slope below `u128::MAX`; only the settled slot
    changes and the occupancy bitmap is untouched. A loss is paid or written off so PnL ends
    `≥ 0`, and the converted profit never exceeds `pnl − reserved`, so the reserve stays covered.
    Hypotheses: Kani's per-account invariant before; the slot is inside the slab (a used slot
    is, `RiskEngine.WF` fixes `accounts.len = MAX_ACCOUNTS`); the slot's PnL is below `2^127`
    (it is an `I128`, `Account.WF`). -/
theorem settle_warmup_to_capital_perAccount {M : Nat} {e e' : RiskEngine} {i : Nat}
    (hinv : PerAccountInv M e) (hu : Percolator.is_used M e i = true) (hs : e.accounts.size = M)
    (hw : (acct e i).pnl < 2 ^ 127) (h : settle_warmup_to_capital M e i = .ok e') :
    PerAccountInv M e' ∧ e'.used = e.used ∧ ∀ j, j ≠ i → acct e' j = acct e j := by
  have hi : i < e.accounts.size := hs ▸ is_used_lt hu
  have hpa : PerAcct (acc e i) := by
    have := hinv i hu
    rw [← acc_eq_acct] at this
    exact this
  rw [← acc_eq_acct] at hw
  obtain ⟨hk, hpa'⟩ := settle_warmup_pa hi hpa hw h
  refine ⟨perAccount_of_keeps hinv hk hpa', hk.1, fun j hj => ?_⟩
  rw [← acc_eq_acct, ← acc_eq_acct]; exact hk.2.2.1 j hj

end ColadaEngine.Percolator.Q3
