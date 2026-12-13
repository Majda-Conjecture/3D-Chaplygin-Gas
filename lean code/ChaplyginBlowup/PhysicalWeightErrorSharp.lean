import ChaplyginBlowup.PhysicalWeightedNeumann

/-! The two off-diagonal blocks of the spatial weight act on orthogonal
summands. Their joint contribution uses the larger coefficient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem offDiagonal_weight_norm (c : ℝ) (g : Space) (U : AcousticFibre) :
    ‖energyPairMap (c⁻¹*⟪g,U.snd⟫,(c^3*U.fst) • g)‖ ≤
      (max (|c|^3) |c⁻¹| * ‖g‖)*‖U‖ := by
  let L := max (|c|^3) |c⁻¹|
  let K := L*‖g‖
  have hL : 0 ≤ L := (abs_nonneg c⁻¹).trans (le_max_right _ _)
  have hK : 0 ≤ K := mul_nonneg hL (norm_nonneg _)
  have hs : ‖c⁻¹*⟪g,U.snd⟫‖ ≤ K*‖U.snd‖ := by
    change ‖c⁻¹*⟪g,U.snd⟫‖ ≤ (L*‖g‖)*‖U.snd‖
    rw [norm_mul,Real.norm_eq_abs c⁻¹,mul_assoc L]
    exact mul_le_mul (le_max_right _ _) (norm_inner_le_norm (𝕜 := ℝ) g U.snd) (norm_nonneg _) hL
  have hv : ‖(c^3*U.fst) • g‖ ≤ K*‖U.fst‖ := by
    rw [norm_smul,norm_mul,norm_pow,Real.norm_eq_abs c]
    calc
      _ = (|c|^3*‖g‖)*‖U.fst‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _)
  have hu : ‖U‖^2 = ‖U.fst‖^2+‖U.snd‖^2 := by
    rw [WithLp.prod_norm_eq_of_L2,Real.sq_sqrt (by positivity)]
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖c⁻¹*⟪g,U.snd⟫‖^2+‖(c^3*U.fst) • g‖^2) ≤ K*‖U‖
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hK (norm_nonneg _),?_⟩
  calc
    _ ≤ (K*‖U.snd‖)^2+(K*‖U.fst‖)^2 := add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) hs 2) (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    _ = (K*‖U‖)^2 := by rw [mul_pow K ‖U‖,hu]; ring

/-- The spatial Neumann multiplier with the manuscript's maximum
between the sound and density coefficients. -/
theorem physicalWeightError_norm_le_max (a : ℝ) {R : ℝ} (hR : 0 < R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) :
    ‖physicalWeightError a R c v z‖ ≤ (‖v z‖+max (|c z|^3) |(c z)⁻¹|)*|a|/(2*R) := by
  let g := conjugatingLogGradient a R z.2
  let L := max (|c z|^3) |(c z)⁻¹|
  have hL : 0 ≤ L := (abs_nonneg _).trans (le_max_right _ _)
  have hg : ‖g‖ ≤ |a|/(2*R) := (conjugatingWeight_log_gradient_bounds a hR z.2).1
  apply opNorm_le_bound _ (div_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) hL) (abs_nonneg _)) (by positivity))
  intro U
  let b : ℝ := ⟪v z,g⟫
  have hEq : physicalWeightError a R c v z U =
      b • U - energyPairMap ((c z)⁻¹*⟪g,U.snd⟫,((c z)^3*U.fst) • g) := by
    rw [physicalWeightError_apply]
    rfl
  have hDiag : ‖b • U‖ ≤ (‖v z‖*‖g‖)*‖U‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℝ) _ _) (norm_nonneg _)
  rw [hEq]
  calc
    _ ≤ ‖b • U‖ + ‖energyPairMap ((c z)⁻¹*⟪g,U.snd⟫,((c z)^3*U.fst) • g)‖ := norm_sub_le _ _
    _ ≤ (‖v z‖*‖g‖)*‖U‖+(L*‖g‖)*‖U‖ := add_le_add hDiag (offDiagonal_weight_norm (c z) g U)
    _ = ((‖v z‖+L)*‖g‖)*‖U‖ := by ring
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (add_nonneg (norm_nonneg _) hL)) (norm_nonneg _)


theorem physicalWeightBound_of_sum {μ : Measure SpaceTime} {v : SpaceTime → Space}
    {c : SpaceTime → ℝ} {K : ℝ} (h : ∀ᵐ z ∂μ, ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ K) :
    ∀ᵐ z ∂μ, ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ K := by
  filter_upwards [h] with z hz
  rw [add_assoc] at hz
  exact (add_le_add le_rfl (max_le (le_add_of_nonneg_right (abs_nonneg _))
    (le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) 3)))).trans hz

set_option maxHeartbeats 6800000 in
theorem exists_physicalWeightError_traceMap_of_max {T a R K : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hK : 0 ≤ K) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ K) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    ∃ E : Trace T EnergySpace →L[ℝ] JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space),
      ‖E‖ ≤ (K*|a|/2)*Real.sqrt T/R ∧
      ∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E U (t,x) = physicalWeightError a R c v (t,x)
          ((traceExtension hT U t : EnergySpace) x) := by
  apply exists_physicalWeightError_traceMap_of_norm_bound hT hR hK c v hM
  filter_upwards [hBd] with z hz
  exact (physicalWeightError_norm_le_max a hR c v z).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz (abs_nonneg _)) (by positivity))

set_option maxHeartbeats 5600000 in
theorem exists_physicalWeightedInverse_of_max {T a R K I : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hK : 0 ≤ K) (hI : 0 ≤ I) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space),
      ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ K)
    (G : JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space) →L[ℝ] Trace T EnergySpace)
    (hG : ‖G‖ ≤ I) (hSmall : I*((K*|a|/2)*Real.sqrt T/R) ≤ 1/2) :
    let F := JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space)
    ∃ (E : Trace T EnergySpace →L[ℝ] F) (L : F →L[ℝ] Trace T EnergySpace),
      ‖L‖ ≤ 2*I ∧
      (∀ U, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        E U (t,x) = physicalWeightError a R c v (t,x) ((traceExtension hT U t : EnergySpace) x)) ∧
      ∀ f, L f = G (f+E (L f)) ∧ ∀ U, U = G (f+E U) → U = L f := by
  intro F
  obtain ⟨E,hE,hRep⟩ := exists_physicalWeightError_traceMap_of_max hT hR hK c v hM hBd
  obtain ⟨L,hL,hEq⟩ := exists_weightedNeumannInverse G E hI hG hE hSmall
  exact ⟨E,L,hL,hRep,hEq⟩

end ChaplyginBlowup.Acoustic
