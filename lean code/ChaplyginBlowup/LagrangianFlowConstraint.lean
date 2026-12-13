import ChaplyginBlowup.LagrangianFlowBounds
import ChaplyginBlowup.LagrangianSolenoidal
import ChaplyginBlowup.SlabOperatorField

/-! The closed Piola constraint associated with the actual inverse flow differential. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff NNReal ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Helmholtz

/-- The inverse spatial differential of the actual flow is a bounded
pointwise multiplier on Bochner (L²), with the flow-distortion bound. -/
theorem exists_inverseFlowJacobian_multiplier_of_contDiffTwo {T K : ℝ} (hK : 0 ≤ K)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U)
    (hmap : MapsTo (flowLift X) O U) (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ K) :
    let E := Lp Space 2 (volume : Measure Space)
    ∃ P : TimeL2 T E →L[ℝ] TimeL2 T E, ‖P‖ ≤ Real.exp (K * T) ∧
      ∀ u : TimeL2 T E, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        (P u t) a = inverseFlowJacobian X (t, a) (u t a) := by
  intro E
  let S := Icc 0 T ×ˢ (univ : Set Space)
  let P (t : ℝ) (a : Space) := inverseFlowJacobian X (t, a)
  have hz (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : (t, a) ∈ S := ⟨ht, mem_univ _⟩
  have hUinv (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : IsUnit (velocityJacobian X (t, a)) := by
    have hXd := (hX.contDiffAt (hO.mem_nhds (hSlab (hz t ht a)))).differentiableAt (by norm_num)
    exact flowJacobian_isUnit hXd
      (flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hinit (fun s hs => hSlab (hz s hs a)) ht).ne'
  have hc : ContinuousOn (inverseFlowJacobian X) S := by
    intro z hzz
    obtain ⟨u, hu⟩ := hUinv z.1 hzz.1 z.2
    have hinv : ContinuousAt Ring.inverse (velocityJacobian X z) :=
      hu ▸ (hasFDerivAt_ringInverse (𝕜 := ℝ) u).continuousAt
    exact (hinv.comp ((jacobian_contDiffOn_one_of_two hO hX).continuousOn.continuousAt
      (hO.mem_nhds (hSlab hzz)))).continuousWithinAt
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) : AEStronglyMeasurable (P t) (volume : Measure Space) := by
    apply Continuous.aestronglyMeasurable
    exact continuousOn_univ.mp (hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun a _ => hz t ht a))
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) : ‖P t a‖ ≤ Real.exp (K * T) := by
    have h := (flowJacobian_norm_bounds_of_contDiffTwo hO hU hX hv hmap hflow hinit
      (fun s hs => hSlab (hz s hs a)) (fun s hs => hA (s, a) (hz s hs a)) ht).2
    exact h.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
  let L : ℝ≥0 := ⟨Real.exp (K * T) * K, mul_nonneg (Real.exp_pos _).le hK⟩
  have hlip (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
      ‖P s a - P t a‖ ≤ L * dist s t := by
    rw [dist_eq_norm]
    apply (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => P r a)
      (f' := fun r => -(P r a * velocityJacobian v (flowLift X (r, a)))) _ _ ht hs
    · intro r hr
      exact (inverseFlowJacobian_hasDerivAt_of_contDiffTwo hO hU hX (hv.of_le (by norm_num)) hmap hflow
        (hSlab (hz r hr a)) (hUinv r hr a)).hasDerivWithinAt
    · intro r hr
      rw [norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul (hb r hr a) (hA (r, a) (hz r hr a))
        (norm_nonneg _) (Real.exp_pos _).le)
  exact exists_slabOperator (Real.exp_pos _).le P hm (fun t ht => Eventually.of_forall (hb t ht))
    (fun s hs t ht => Eventually.of_forall (hlip s hs t ht))

theorem exists_inverseFlowJacobian_multiplier {T K : ℝ} (hK : 0 ≤ K)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U) (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ K) :
    let E := Lp Space 2 (volume : Measure Space)
    ∃ P : TimeL2 T E →L[ℝ] TimeL2 T E, ‖P‖ ≤ Real.exp (K * T) ∧
      ∀ u : TimeL2 T E, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        (P u t) a = inverseFlowJacobian X (t, a) (u t a) :=
  exists_inverseFlowJacobian_multiplier_of_contDiffTwo hK hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hmap hflow hinit hSlab hA

set_option maxHeartbeats 650000 in
/-- The Piola constraint for the mass-scaled displacement is the kernel of
the actual inverse-flow multiplier followed by the ordinary gradient projection. -/
theorem exists_flowSolenoidalConstraint_of_contDiffTwo {T K : ℝ} (hK : 0 ≤ K)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U)
    (hmap : MapsTo (flowLift X) O U) (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ K) :
    ∃ Q : TimeL2 T (Fields volume) →L[ℝ] TimeL2 T (Fields volume),
      ∀ z : TimeL2 T (Fields volume), Q z = 0 ↔ ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest,
        (∫ a, ⟪inverseFlowJacobian X (t, a) (z t a), gradient φ a⟫) = 0 := by
  obtain ⟨P, _, hP⟩ := exists_inverseFlowJacobian_multiplier_of_contDiffTwo hK hO hU hX hv hmap hflow hinit hSlab hA
  refine ⟨solenoidalConstraint T P, fun z => (solenoidalConstraint_eq_zero_iff P z).trans ?_⟩
  apply eventually_congr
  filter_upwards [hP z] with t ht
  have hφ (φ : ScalarTest) : (∫ a, ⟪P z t a, gradient φ a⟫) =
      ∫ a, ⟪inverseFlowJacobian X (t, a) (z t a), gradient φ a⟫ :=
    integral_congr_ae (ht.mono fun a ha => congrArg (fun b : Space => ⟪b, gradient φ a⟫) ha)
  exact forall_congr' fun φ => (hφ φ) ▸ Iff.rfl

theorem exists_flowSolenoidalConstraint {T K : ℝ} (hK : 0 ≤ K)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U) (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ K) :
    ∃ Q : TimeL2 T (Fields volume) →L[ℝ] TimeL2 T (Fields volume),
      ∀ z : TimeL2 T (Fields volume), Q z = 0 ↔ ∀ᵐ t ∂timeMeasure T, ∀ φ : ScalarTest,
        (∫ a, ⟪inverseFlowJacobian X (t, a) (z t a), gradient φ a⟫) = 0 :=
  exists_flowSolenoidalConstraint_of_contDiffTwo hK hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hmap hflow hinit hSlab hA

end ChaplyginBlowup.Acoustic
