/-
  Refinement: the limb-level conversions (`ColadaEngine.Limbs`, `Limbs/Convert.lean`) return
  exactly what the `Nat` specifications (`Spec/Convert.lean`, `Spec/Partition.lean`) return,
  value and error variant, for every input of the Rust types. A Rust `u128` price is a `Nat`
  below `2 ^ 128`: that bound is the only hypothesis, and it is the Rust type itself.
-/
import ColadaEngine.Limbs.Convert
import ColadaEngine.Proofs.U256
import ColadaEngine.Proofs.Partition

namespace ColadaEngine.Proofs.ConvertRefines

open ColadaEngine.Limbs (U256)

/-! ### Glue -/

theorem bind_ref {α β σ τ ε : Type} (abs₁ : α → σ) (abs₂ : β → τ)
    {m : Except ε α} {m' : Except ε σ} {f : α → Except ε β} {g : σ → Except ε τ}
    (hm : m.map abs₁ = m') (hf : ∀ a, (f a).map abs₂ = g (abs₁ a)) :
    (m >>= f).map abs₂ = m' >>= g := by
  cases m with
  | error e => subst hm; rfl
  | ok a => subst hm; exact hf a

theorem map_id' {α ε : Type} (m : Except ε α) : m.map id = m := by
  cases m <;> rfl

theorem ok_map {α β ε : Type} (f : α → β) (a : α) :
    (Except.ok a : Except ε α).map f = .ok (f a) := rfl

theorem err_map {α β ε : Type} (f : α → β) (e : ε) :
    (Except.error e : Except ε α).map f = .error e := rfl

/-! ### Each `U256` operation, stated with the helpers of `Spec/Convert.lean` -/

theorem checkU256_eq (x : Nat) :
    Convert.checkU256 x = if x < 2 ^ 256 then .ok x else .error .u256Overflow := by
  unfold Convert.checkU256 U256_MAX
  by_cases h : x < 2 ^ 256
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem mulU64 (x : U256) (r : UInt64) :
    (x.checkedMulU64 r).map U256.toNat = Convert.checkU256 (x.toNat * r.toNat) := by
  rw [checkedMulU64_refines, checkU256_eq]; rfl

theorem mulU128 (x : U256) (r : Nat) (hr : r < 2 ^ 128) :
    (x.checkedMulU128 r).map U256.toNat = Convert.checkU256 (x.toNat * r) := by
  rw [checkedMulU128_refines x r hr, checkedMulU128_eq, checkU256_eq]

theorem shl (x : U256) : x.checkedShl64.map U256.toNat = Convert.shl64 x.toNat := by
  rw [checkedShl64_refines]; rfl

theorem divFloor (n d : U256) :
    (do let p ← n.divRemBounded d; pure p.1 : Except MathError U256).map U256.toNat =
      Convert.divFloor n.toNat d.toNat := by
  have h := divRemBounded_refines n d
  unfold Convert.divFloor
  cases hm : U256.divRemBounded n d with
  | error e =>
    rw [hm] at h
    unfold Spec.divRemBounded at h
    split at h
    · next hd =>
      rw [ite_eq_left hd]; injection h with h; subst h; rfl
    · exact absurd h (by intro h'; cases h')
  | ok p =>
    rw [hm] at h
    unfold Spec.divRemBounded at h
    split at h
    · exact absurd h (by intro h'; cases h')
    · next hd =>
      rw [ite_eq_right hd]
      simp only [ok_map, Except.ok.injEq, Prod.mk.injEq] at h
      show Except.ok p.1.toNat = _
      rw [h.1]

theorem divCeil (n d : U256) :
    (n.divCeilBounded d).map U256.toNat = Convert.divCeil n.toNat d.toNat := by
  rw [divCeilBounded_refines, divCeilBounded_eq _ _ (U256.toNat_lt n)]; rfl

theorem tryU64 (x : U256) : x.tryU64.map UInt64.toNat = Convert.tryU64 x.toNat := by
  rw [tryU64_refines]
  unfold Spec.tryU64 Convert.tryU64 U64_MAX
  by_cases h : x.toNat < 2 ^ 64
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem fromU64_toNat (v : UInt64) : (U256.fromU64 v).toNat = v.toNat := fromU64_refines v

theorem fromU128_toNat (v : Nat) (hv : v < 2 ^ 128) : (U256.fromU128 v).toNat = v :=
  fromU128_refines v hv

/-! ### Refinements -/

/-- Same scale, same refusal, for every `u8`. -/
theorem collateralScale_refines (d : UInt8) :
    (Limbs.collateralScale d).map UInt64.toNat = collateralScale d.toNat := by
  unfold Limbs.collateralScale
  by_cases h6 : d = 6
  · subst h6; rfl
  by_cases h7 : d = 7
  · subst h7; rfl
  by_cases h8 : d = 8
  · subst h8; rfl
  by_cases h9 : d = 9
  · subst h9; rfl
  rw [ite_eq_right h6, ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]
  have : d.toNat ≠ 6 := fun h => h6 (UInt8.toNat_inj.mp h)
  have : d.toNat ≠ 7 := fun h => h7 (UInt8.toNat_inj.mp h)
  have : d.toNat ≠ 8 := fun h => h8 (UInt8.toNat_inj.mp h)
  have : d.toNat ≠ 9 := fun h => h9 (UInt8.toNat_inj.mp h)
  unfold collateralScale
  split <;> first | rfl | omega

/-- The quote value of a `u64` amount of atoms at a `u128` price, as the limbs compute it, is the
specification's value, and the limbs refuse exactly where the specification refuses. -/
theorem quoteE6FloorWide_refines (atoms : UInt64) (price : Nat) (hp : price < 2 ^ 128)
    (d : UInt8) :
    (Limbs.quoteE6FloorWide atoms price d).map U256.toNat =
      quoteE6FloorWide atoms.toNat price d.toNat := by
  unfold Limbs.quoteE6FloorWide quoteE6FloorWide
  refine bind_ref UInt64.toNat U256.toNat (collateralScale_refines d) (fun scale => ?_)
  by_cases h0 : price = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  refine bind_ref U256.toNat U256.toNat (by rw [mulU128 _ _ hp, fromU64_toNat]) (fun n1 => ?_)
  refine bind_ref U256.toNat U256.toNat (by rw [mulU64]; rfl) (fun num => ?_)
  refine bind_ref U256.toNat U256.toNat (by rw [shl, fromU64_toNat]) (fun den => ?_)
  exact divFloor num den

theorem envelope_ref (m : Except MathError U256) :
    (Limbs.envelope m).map U256.toNat = Convert.overflowToEnvelope (m.map U256.toNat) := by
  cases m with
  | ok a => rfl
  | error e => cases e <;> rfl

/-- The atoms-per-quote ratio is built exactly as specified, with the same refusals
(`InvalidDecimals`, `ZeroPrice`, `OutOfEnvelope` for a numerator past `2^256`,
`U256Overflow` for a denominator past it). -/
theorem atomRatioWide_refines (quote : U256) (price : Nat) (hp : price < 2 ^ 128) (d : UInt8) :
    (Limbs.atomRatioWide quote price d).map (fun p => (p.1.toNat, p.2.toNat)) =
      atomRatioWide quote.toNat price d.toNat := by
  unfold Limbs.atomRatioWide atomRatioWide
  refine bind_ref UInt64.toNat _ (collateralScale_refines d) (fun scale => ?_)
  by_cases h0 : price = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  refine bind_ref U256.toNat _ ?_ (fun num => ?_)
  · rw [envelope_ref]
    congr 1
    exact bind_ref U256.toNat U256.toNat (mulU64 quote scale) (fun a => shl a)
  refine bind_ref U256.toNat _ (by rw [mulU64, fromU128_toNat _ hp]; rfl) (fun den => ?_)
  rfl

/-- The atoms charged for a quote amount, rounded up, are exactly the specified ones. -/
theorem atomsDebitCeilWide_refines (quote : U256) (price : Nat) (hp : price < 2 ^ 128)
    (d : UInt8) :
    (Limbs.atomsDebitCeilWide quote price d).map U256.toNat =
      atomsDebitCeilWide quote.toNat price d.toNat := by
  unfold Limbs.atomsDebitCeilWide atomsDebitCeilWide
  refine bind_ref _ U256.toNat (atomRatioWide_refines quote price hp d) (fun p => ?_)
  obtain ⟨n, den⟩ := p
  exact divCeil n den

/-- The atoms paid for a quote amount, rounded down, are exactly the specified ones. -/
theorem atomsPayoutFloorWide_refines (quote : U256) (price : Nat) (hp : price < 2 ^ 128)
    (d : UInt8) :
    (Limbs.atomsPayoutFloorWide quote price d).map U256.toNat =
      atomsPayoutFloorWide quote.toNat price d.toNat := by
  unfold Limbs.atomsPayoutFloorWide atomsPayoutFloorWide
  refine bind_ref _ U256.toNat (atomRatioWide_refines quote price hp d) (fun p => ?_)
  obtain ⟨n, den⟩ := p
  exact divFloor n den

/-- The margin credit of an amount of atoms is exactly the specified one. -/
theorem creditedQuoteE6Wide_refines (atoms : UInt64) (pLo : Nat) (hp : pLo < 2 ^ 128)
    (d : UInt8) :
    (Limbs.creditedQuoteE6Wide atoms pLo d).map U256.toNat =
      creditedQuoteE6Wide atoms.toNat pLo d.toNat := by
  unfold Limbs.creditedQuoteE6Wide creditedQuoteE6Wide
  refine bind_ref U256.toNat _ (quoteE6FloorWide_refines atoms pLo hp d) (fun raw => ?_)
  refine bind_ref U256.toNat _ (by rw [mulU64]; rfl) (fun num => ?_)
  rw [divFloor, fromU64_toNat]; rfl

theorem l0_eq (v : U256) : v.l0.toNat = v.toNat % 2 ^ 64 := by
  have h : v.toNat = v.l0.toNat + 2 ^ 64 * (v.l1.toNat + 2 ^ 64 * v.l2.toNat +
      2 ^ 128 * v.l3.toNat) := by
    simp only [U256.toNat]; omega
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.l0.toNat_lt]

theorem cmp_gt (a b : Nat) : (Spec.compare a b == .gt) = decide (a > b) := by
  unfold Spec.compare
  by_cases h1 : a < b
  · have : ¬ a > b := by omega
    rw [ite_eq_left h1]; simp [this]
  · rw [ite_eq_right h1]
    by_cases h2 : a = b
    · rw [ite_eq_left h2]; simp [h2]
    · have : a > b := by omega
      rw [ite_eq_right h2]; simp [this]

/-- The capped quote is exactly the specified one: the cap above it, the low limb below. -/
theorem capQuoteWide_refines (v : U256) (c : UInt64) :
    (Limbs.capQuoteWide v c).toNat = capQuoteWide v.toNat c.toNat := by
  unfold Limbs.capQuoteWide capQuoteWide
  rw [compare_refines, fromU64_toNat, cmp_gt]
  by_cases hg : v.toNat > c.toNat
  · rw [ite_eq_left (by simp [hg]), ite_eq_left hg]
  · rw [ite_eq_right (by simp [hg]), ite_eq_right hg, l0_eq]

/-- The opening requirement (pre-haircut quote and atoms) is exactly the specified one, with
the same refusals. `prices.pLo` is a Rust `u128` field. -/
theorem openPreHaircutRequirement_refines (im : UInt64) (prices : PriceBoundsQ64)
    (hp : prices.pLo < 2 ^ 128) (d : UInt8) (free : UInt64) :
    (Limbs.openPreHaircutRequirement im prices d free).map Limbs.OpenRequirement.toSpec =
      openPreHaircutRequirement im.toNat prices d.toNat free.toNat := by
  unfold Limbs.openPreHaircutRequirement openPreHaircutRequirement
  refine bind_ref UInt64.toNat _ (collateralScale_refines d) (fun _ => ?_)
  refine bind_ref U256.toNat _ (by rw [mulU64, fromU64_toNat]; rfl) (fun preNum => ?_)
  refine bind_ref U256.toNat _ (by rw [divCeil, fromU64_toNat]; rfl) (fun req => ?_)
  refine bind_ref U256.toNat _ (atomsDebitCeilWide_refines req prices.pLo hp d) (fun rw => ?_)
  refine bind_ref UInt64.toNat _ (tryU64 rw) (fun atoms => ?_)
  by_cases h : atoms > free
  · have h' : atoms.toNat > free.toNat := UInt64.lt_iff_toNat_lt.mp h
    rw [ite_eq_left h, ite_eq_left h']; rfl
  · have h' : ¬ atoms.toNat > free.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    rw [ite_eq_right h, ite_eq_right h']; rfl

theorem tail_ref (th : U256) (deb cov loss : UInt64) :
    (if cov ≤ loss then (do let u ← pure (loss - cov); pure ⟨th, deb, cov, u⟩)
      else (do let u ← throw .u256Underflow; pure ⟨th, deb, cov, u⟩) :
        Except MathError Limbs.FinalDebitPartition).map Limbs.FinalDebitPartition.toSpec =
      (if cov.toNat ≤ loss.toNat then
          (do let u ← pure (loss.toNat - cov.toNat); pure ⟨th.toNat, deb.toNat, cov.toNat, u⟩)
        else (do let u ← throw .u256Underflow; pure ⟨th.toNat, deb.toNat, cov.toNat, u⟩) :
        Except MathError FinalDebitPartition) := by
  by_cases h : cov ≤ loss
  · have h' : cov.toNat ≤ loss.toNat := UInt64.le_iff_toNat_le.mp h
    rw [ite_eq_left h, ite_eq_left h']
    show Except.ok _ = Except.ok _
    simp only [Limbs.FinalDebitPartition.toSpec, UInt64.toNat_sub_of_le _ _ h]
  · have h' : ¬ cov.toNat ≤ loss.toNat := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    rw [ite_eq_right h, ite_eq_right h']; rfl

/-- The loss partition is exactly the specified one, field by field, with the same refusals.
`prices.pLo` is a Rust `u128` field. -/
theorem finalDebitPartition_refines (loss : UInt64) (prices : PriceBoundsQ64)
    (hp : prices.pLo < 2 ^ 128) (d : UInt8) (eligible : UInt64) :
    (Limbs.finalDebitPartition loss prices d eligible).map Limbs.FinalDebitPartition.toSpec =
      finalDebitPartition loss.toNat prices d.toNat eligible.toNat := by
  unfold Limbs.finalDebitPartition finalDebitPartition
  refine bind_ref UInt64.toNat _ (collateralScale_refines d) (fun _ => ?_)
  refine bind_ref U256.toNat _ (by rw [atomsDebitCeilWide_refines _ _ hp, fromU64_toNat])
    (fun th => ?_)
  have hc : (U256.compare th (U256.fromU64 eligible) != .gt) =
      decide (th.toNat ≤ eligible.toNat) := by
    show (!(U256.compare th (U256.fromU64 eligible) == .gt)) = _
    rw [compare_refines, fromU64_toNat, cmp_gt]
    by_cases h : th.toNat ≤ eligible.toNat
    · have : ¬ th.toNat > eligible.toNat := by omega
      simp [h, this]
    · have : th.toNat > eligible.toNat := by omega
      simp [h, this]
  simp only [hc]
  by_cases hle : th.toNat ≤ eligible.toNat
  · simp only [hle, decide_true, ite_true]
    refine bind_ref UInt64.toNat _ (tryU64 th) (fun deb => ?_)
    refine bind_ref UInt64.toNat _ rfl (fun cov => ?_)
    exact tail_ref th deb cov loss
  · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
    refine bind_ref UInt64.toNat _ rfl (fun deb => ?_)
    refine bind_ref U256.toNat _ (quoteE6FloorWide_refines deb prices.pLo hp d) (fun v => ?_)
    rw [← capQuoteWide_refines]
    exact tail_ref th deb (Limbs.capQuoteWide v loss) loss

/-- The displayed sub-atom bound is exactly the specified one. `prices.pHi` is a Rust `u128`
field. -/
theorem displayedSubatomImpairmentBoundQuoteE6_refines (prices : PriceBoundsQ64)
    (hp : prices.pHi < 2 ^ 128) (d : UInt8) :
    (Limbs.displayedSubatomImpairmentBoundQuoteE6 prices d).map U256.toNat =
      displayedSubatomImpairmentBoundQuoteE6 prices d.toNat := by
  unfold Limbs.displayedSubatomImpairmentBoundQuoteE6 displayedSubatomImpairmentBoundQuoteE6
  refine bind_ref UInt64.toNat _ (collateralScale_refines d) (fun scale => ?_)
  refine bind_ref U256.toNat _ (by rw [mulU64, fromU128_toNat _ hp]; rfl) (fun num => ?_)
  refine bind_ref U256.toNat _ (by rw [shl, fromU64_toNat]) (fun den => ?_)
  exact divCeil num den

/-! ### The headline theorems, for the limb code

Each corollary below transports a theorem of `Proofs/Rounding.lean` or `Proofs/Partition.lean`
from the `Nat` specification to the limb code through the refinement above. `p < 2 ^ 128` is
the Rust `u128` type of the price; `Limbs.collateralScale d = .ok s` names the scale of the
decimals the call accepted. Notation: `D = s * 2^64`, `P = price * 10^6`. -/

theorem ok_of_ref {α σ ε : Type} {f : α → σ} {m : Except ε α} {m' : Except ε σ} {r : α}
    (href : m.map f = m') (h : m = .ok r) : m' = .ok (f r) := by
  rw [← href, h]; rfl

theorem scale_ok {d : UInt8} {s : UInt64} (h : Limbs.collateralScale d = .ok s) :
    collateralScale d.toNat = .ok s.toNat := ok_of_ref (collateralScale_refines d) h

/-- The quote value the limbs compute for `atoms` is never above their exact value: a user is
never credited a fraction of a quote unit their atoms are not worth. -/
theorem limb_quote_rounds_down {a : UInt64} {p : Nat} {d : UInt8} {v : U256} {s : UInt64}
    (hp : p < 2 ^ 128) (h : Limbs.quoteE6FloorWide a p d = .ok v)
    (hs : Limbs.collateralScale d = .ok s) :
    v.toNat * (s.toNat * Q64) ≤ a.toNat * (p * E6) ∧
      a.toNat * (p * E6) < (v.toNat + 1) * (s.toNat * Q64) :=
  quoteE6FloorWide_rounds_down (ok_of_ref (quoteE6FloorWide_refines a p hp d) h) (scale_ok hs)

/-- Payout never overpays: the atoms the limbs pay for a quote amount are worth at most that
amount, and one atom more would be worth more. -/
theorem limb_payout_never_overpays {q : U256} {p : Nat} {d : UInt8} {b : U256} {s : UInt64}
    (hp : p < 2 ^ 128) (h : Limbs.atomsPayoutFloorWide q p d = .ok b)
    (hs : Limbs.collateralScale d = .ok s) :
    b.toNat * (p * E6) ≤ q.toNat * (s.toNat * Q64) ∧
      q.toNat * (s.toNat * Q64) < (b.toNat + 1) * (p * E6) :=
  atomsPayoutFloorWide_rounds_down (ok_of_ref (atomsPayoutFloorWide_refines q p hp d) h)
    (scale_ok hs)

/-- Debit always covers: the atoms the limbs take for a quote amount are worth at least that
amount, and one atom fewer would not be. -/
theorem limb_debit_always_covers {q : U256} {p : Nat} {d : UInt8} {c : U256} {s : UInt64}
    (hp : p < 2 ^ 128) (h : Limbs.atomsDebitCeilWide q p d = .ok c)
    (hs : Limbs.collateralScale d = .ok s) :
    q.toNat * (s.toNat * Q64) ≤ c.toNat * (p * E6) ∧
      c.toNat * (p * E6) < q.toNat * (s.toNat * Q64) + p * E6 :=
  atomsDebitCeilWide_rounds_up (ok_of_ref (atomsDebitCeilWide_refines q p hp d) h) (scale_ok hs)

/-- The margin credit the limbs compute is at most half the atoms' exact value. -/
theorem limb_credit_rounds_down {a : UInt64} {p : Nat} {d : UInt8} {c : U256} {s : UInt64}
    (hp : p < 2 ^ 128) (h : Limbs.creditedQuoteE6Wide a p d = .ok c)
    (hs : Limbs.collateralScale d = .ok s) :
    2 * c.toNat * (s.toNat * Q64) ≤ a.toNat * (p * E6) ∧
      a.toNat * (p * E6) < (2 * c.toNat + 2) * (s.toNat * Q64) :=
  creditedQuoteE6Wide_rounds_down (ok_of_ref (creditedQuoteE6Wide_refines a p hp d) h)
    (scale_ok hs)

/-- The partition the limbs compute conserves the loss: covered plus uncovered is the loss. -/
theorem limb_partition_conserves {loss : UInt64} {pr : PriceBoundsQ64} {d : UInt8}
    {e : UInt64} {r : Limbs.FinalDebitPartition} (hp : pr.pLo < 2 ^ 128)
    (h : Limbs.finalDebitPartition loss pr d e = .ok r) :
    r.coveredLossQuoteE6.toNat + r.uncoveredLossQuoteE6.toNat = loss.toNat :=
  finalDebitPartition_conserves (ok_of_ref (finalDebitPartition_refines loss pr hp d e) h)

/-- The limbs never debit more atoms than were eligible. -/
theorem limb_partition_debit_le_eligible {loss : UInt64} {pr : PriceBoundsQ64} {d : UInt8}
    {e : UInt64} {r : Limbs.FinalDebitPartition} (hp : pr.pLo < 2 ^ 128)
    (h : Limbs.finalDebitPartition loss pr d e = .ok r) :
    r.debitedAtoms.toNat ≤ e.toNat :=
  finalDebitPartition_debit_le_eligible (ok_of_ref (finalDebitPartition_refines loss pr hp d e) h)

/-- The covered loss the limbs book is backed: the debited atoms are worth at least it at
`p_lo`. -/
theorem limb_partition_covered_backed {loss : UInt64} {pr : PriceBoundsQ64} {d : UInt8}
    {e : UInt64} {r : Limbs.FinalDebitPartition} {s : UInt64} (hp : pr.pLo < 2 ^ 128)
    (h : Limbs.finalDebitPartition loss pr d e = .ok r) (hs : Limbs.collateralScale d = .ok s) :
    r.coveredLossQuoteE6.toNat * (s.toNat * Q64) ≤ r.debitedAtoms.toNat * (pr.pLo * E6) :=
  finalDebitPartition_covered_backed (ok_of_ref (finalDebitPartition_refines loss pr hp d e) h)
    (scale_ok hs)

/-- The open requirement the limbs compute is exact: twice the initial margin, and the fewest
atoms whose credit at `p_lo` reaches the initial margin. -/
theorem limb_open_requirement_exact {im : UInt64} {pr : PriceBoundsQ64} {d : UInt8}
    {free : UInt64} {r : Limbs.OpenRequirement} (hp : pr.pLo < 2 ^ 128)
    (h : Limbs.openPreHaircutRequirement im pr d free = .ok r) :
    r.requiredPreHaircutQuoteE6Wide.toNat = 2 * im.toNat ∧
    (∃ c, creditedQuoteE6Wide r.requiredAllocationAtoms.toNat pr.pLo d.toNat = .ok c ∧
      im.toNat ≤ c) ∧
    (∀ a c, creditedQuoteE6Wide a pr.pLo d.toNat = .ok c → im.toNat ≤ c →
      r.requiredAllocationAtoms.toNat ≤ a) :=
  openPreHaircutRequirement_exact
    (ok_of_ref (openPreHaircutRequirement_refines im pr hp d free) h) (by unfold U128_MAX; omega)

/-- The display bound the limbs compute is one atom's value at `p_hi`, rounded up. -/
theorem limb_display_bound {pr : PriceBoundsQ64} {d : UInt8} {b : U256} {s : UInt64}
    (hp : pr.pHi < 2 ^ 128) (h : Limbs.displayedSubatomImpairmentBoundQuoteE6 pr d = .ok b)
    (hs : Limbs.collateralScale d = .ok s) :
    pr.pHi * E6 ≤ b.toNat * (s.toNat * Q64) ∧
      b.toNat * (s.toNat * Q64) < pr.pHi * E6 + s.toNat * Q64 :=
  displayedSubatomImpairmentBoundQuoteE6_bounds
    (ok_of_ref (displayedSubatomImpairmentBoundQuoteE6_refines pr hp d) h) (scale_ok hs)

/-- Converting atoms to quote and the quote back to atoms through the limbs never gives back
more atoms than were put in. -/
theorem limb_round_trip_never_gains_atoms {a : UInt64} {p : Nat} {d : UInt8} {v b : U256}
    {s : UInt64} (hp : p < 2 ^ 128) (hv : Limbs.quoteE6FloorWide a p d = .ok v)
    (hb : Limbs.atomsPayoutFloorWide v p d = .ok b) (hs : Limbs.collateralScale d = .ok s) :
    b.toNat ≤ a.toNat ∧ a.toNat * (p * E6) < (b.toNat + 1) * (p * E6) + s.toNat * Q64 :=
  round_trip_atoms (ok_of_ref (quoteE6FloorWide_refines a p hp d) hv)
    (ok_of_ref (atomsPayoutFloorWide_refines v p hp d) hb) (scale_ok hs)

/-- At the identity price (`2^64`, six decimals) the limbs value every `u64` amount of atoms
at exactly that many quote units. -/
theorem limb_identity_quote (a : UInt64) :
    (Limbs.quoteE6FloorWide a Q64 6).map U256.toNat = .ok a.toNat :=
  (quoteE6FloorWide_refines a Q64 (by unfold Q64; decide) 6).trans
    (quoteE6FloorWide_identity (by have := a.toNat_lt; unfold U64_MAX; omega))

end ColadaEngine.Proofs.ConvertRefines
