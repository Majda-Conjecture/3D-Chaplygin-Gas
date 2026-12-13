import ChaplyginBlowup.OuterClosedPhysicalDerivativeClass

/-! The post-Newton state and its four actual flow fields have the common
weighted class of eq:round7-outer-actual-class-update at the selected order.
The same low-order budget includes the radius of the corrected state. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 5500000 in
theorem exists_closed_outer_state_flow_scheduled_envelope :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ {T a R B Bflow speed K y C Cq L : ℝ} {f : Flow},
      0 < T → 0 ≤ a → a ≤ 3/2 → max 1 T ≤ R → 0 ≤ speed → speed ≤ 1 →
      1 ≤ K → Real.log K ≤ Bflow → 1 ≤ y → 0 ≤ C →
      C₀*(1+C) ≤ Cq → 16*(1+Cq) ≤ L → L ≤ y^(1/8:ℝ) →
      max 0 B+max 0 Bflow+Real.log (1+T)+Real.log R ≤ C*(1+y^(3/4:ℝ)) →
      WeightedSeedStateClass f T a R B →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
        (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
      ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      ClosedSlabFlowRegularity T X (Function.uncurry f.v) →
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
      (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
      let ν := densityMeasure fun x => conjugatingWeight a R x^2
      let bound (m : ℕ) := (m.factorial:ℝ)^2*Real.exp (2*y^(7/8:ℝ)*(1+(m:ℝ)^16))
      let Pay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Space → E) (m : ℕ) :=
        let J := iteratedFDeriv ℝ m U
        MemLp J 2 ν ∧ lpNorm J 2 ν ≤ bound m ∧ ∀ x, conjugatingWeight a R x*‖J x‖ ≤ bound m
      Real.log R ≤ 2*y^(7/8:ℝ) ∧ ∀ (i : Fin 3) (t : I) m,
        Pay (fun x => iteratedDerivWithin i.val (fun s => flowSoundField f (s,x)) I (t:ℝ)) m ∧
        Pay (fun x => iteratedDerivWithin i.val (fun s => Φ s x-x) I (t:ℝ)) m ∧
        Pay (fun x => iteratedDerivWithin i.val (fun s => (Φ s).symm x-x) I (t:ℝ)) m ∧
        Pay (fun x => iteratedDerivWithin i.val (fun s => velocityJacobian X (s,x)-1) I (t:ℝ)) m ∧
        Pay (fun x => iteratedDerivWithin i.val (fun s => inverseFlowJacobian X (s,x)-1) I (t:ℝ)) m := by
  obtain ⟨c,hc,stateFlow⟩ := exists_closed_outer_state_flow_logarithmic_class
  let C₀ := max 1 c
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  refine ⟨C₀,hC₀,?_⟩
  intro T a R B Bflow speed K y C Cq L f hT ha ha' hR hSpeed hSpeed₁ hK hKlog
    hy hC hPrice hL hSchedule budget weighted smooth speedBound Φ atZero I S X Y
    regular forward inverse jac ν bound Pay
  have hR₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have logR₀ : 0 ≤ Real.log R := Real.log_nonneg hR₁
  have coreBudget : max 0 B+max 0 Bflow+Real.log (1+T) ≤ C*(1+y^(3/4:ℝ)) :=
    (le_add_of_nonneg_right logR₀).trans budget
  have hCq : C ≤ Cq := calc
    _ ≤ 1+C := le_add_of_nonneg_left zero_le_one
    _ ≤ C₀*(1+C) := le_mul_of_one_le_left (by positivity) hC₀
    _ ≤ _ := hPrice
  have hCq₀ := hC.trans hCq
  have hPower : 0 ≤ y^(3/4:ℝ) := Real.rpow_nonneg (zero_le_one.trans hy) _
  have hRate : 0 ≤ 1+y^(3/4:ℝ) := add_nonneg zero_le_one hPower
  have logBudget : Real.log R ≤ Cq*(1+y^(3/4:ℝ)) := calc
    _ ≤ max 0 B+max 0 Bflow+Real.log (1+T)+Real.log R :=
      le_add_of_nonneg_left (add_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))
        (Real.log_nonneg (le_add_of_nonneg_right hT.le)))
    _ ≤ _ := budget
    _ ≤ _ := mul_le_mul_of_nonneg_right hCq hRate
  have radiusCost : Real.log R+Real.log 1+0 ≤ Cq*(1+y^(3/4:ℝ)) := by
    simpa only [Real.log_one,add_zero] using logBudget
  have payRadius := outer_stage_weight_of_logarithmic_class (H := R) (r := 1) (A := 0)
    hy hL hSchedule hCq₀ hR₁ le_rfl le_rfl radiusCost 0
  have hRadius : Real.log R ≤ 2*y^(7/8:ℝ) := by
    apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le hR₁)).2
    simpa [DerivativeWeight.weight] using payRadius
  obtain ⟨H,r,A,hH,hr,hA,cost,jets,state⟩ := stateFlow hT ha ha' hR hSpeed hSpeed₁
    hK hKlog hPower hC coreBudget weighted smooth speedBound Φ atZero regular forward inverse jac
  have total : Real.log H+Real.log r+A ≤ Cq*(1+y^(3/4:ℝ)) := cost.trans
    (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity)).trans hPrice) hRate)
  have paid {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Space → E}
      (hU : WeightedSpatialJets a R A r H U) (m : ℕ) : Pay U m :=
    hU.outer_layer_envelope hy hL hSchedule hCq₀ hH hr hA total m
  refine ⟨hRadius,?_⟩
  intro i t m
  obtain ⟨hfwd,hinv,hF,hG⟩ := jets i t
  exact ⟨paid (state i t) m,paid hfwd m,paid hinv m,paid hF m,paid hG m⟩

end ChaplyginBlowup.Seed
