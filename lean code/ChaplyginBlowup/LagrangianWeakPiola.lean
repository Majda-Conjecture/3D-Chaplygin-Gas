import ChaplyginBlowup.LagrangianChangeOfVariables
import ChaplyginBlowup.TestSobolev
import Mathlib.Analysis.Normed.Operator.Banach

/-! The weak Piola identity for spatial mass-divergence tests. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Helmholtz

/-- Pull a compact scalar test back through a smooth spatial homeomorphism. -/
def pullbackScalarTest (X : Space ≃ₜ Space) (hX : ContDiff ℝ ∞ (X : Space → Space))
    (φ : ScalarTest) : ScalarTest :=
  ⟨(φ : Space → ℝ) ∘ X, φ.contDiff.comp hX, φ.hasCompactSupport.comp_homeomorph X, fun _ _ => trivial⟩

private theorem gradient_pullbackScalarTest (X : Space ≃ₜ Space) (hX : ContDiff ℝ ∞ (X : Space → Space))
    (φ : ScalarTest) (a : Space) :
    gradient (pullbackScalarTest X hX φ) a =
      (fderiv ℝ (X : Space → Space) a).adjoint (gradient φ (X a)) := by
  have hφ := (φ.contDiff.differentiable (by simp)).differentiableAt (x := X a)
  have hXd := (hX.differentiable (by simp)).differentiableAt (x := a)
  apply ext_inner_right ℝ
  intro e
  rw [inner_gradient_left, adjoint_inner_left, inner_gradient_left]
  change fderiv ℝ ((φ : Space → ℝ) ∘ X) a e = _
  rw [fderiv_comp a hφ hXd, comp_apply]

/-- The positive spatial determinant sends the pulled-back density to the
physical density under change of variables. -/
theorem measurePreserving_spatial_mass {X : Space ≃ₜ Space} (hX : ContDiff ℝ ∞ (X : Space → Space))
    {ρ : Space → ℝ} (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hJ : ∀ a, 0 ≤ (fderiv ℝ (X : Space → Space) a).det) :
    MeasurePreserving X (massMeasure (fun a => ρ (X a) * (fderiv ℝ (X : Space → Space) a).det))
      (massMeasure ρ) := by
  let j (a : Space) := ENNReal.ofReal |(fderiv ℝ (X : Space → Space) a).det|
  let r (x : Space) := ENNReal.ofReal (ρ x)
  let μ : Measure Space := volume
  have hXm : Measurable (X : Space → Space) := X.continuous.measurable
  have hr : Measurable r := ENNReal.measurable_ofReal.comp hρ
  have hj : AEMeasurable j μ := (ENNReal.measurable_ofReal.comp
    ((ContinuousLinearMap.continuous_det.comp (hX.continuous_fderiv (by simp))).abs.measurable)).aemeasurable
  have hJmap : (μ.withDensity j).map X = μ := by
    have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := μ) (s := univ)
      MeasurableSet.univ.nullMeasurableSet
      (fun a _ => ((hX.differentiable (by simp)) a).hasFDerivAt.hasFDerivWithinAt)
      X.injective.injOn
    simpa only [Measure.restrict_univ, Set.image_univ, X.surjective.range_eq] using h
  have he : (fun a => ENNReal.ofReal (ρ (X a) * (fderiv ℝ (X : Space → Space) a).det)) =
      j * (r ∘ X) := by
    funext a
    simp only [Pi.mul_apply, j, r, Function.comp_apply, abs_of_nonneg (hJ a),
      ENNReal.ofReal_mul (hρ₀ (X a)), mul_comm]
  refine ⟨hXm, ?_⟩
  change (μ.withDensity _).map X = μ.withDensity r
  rw [he, withDensity_mul₀ hj (hr.comp hXm).aemeasurable]
  ext s hs
  rw [Measure.map_apply hXm hs, withDensity_apply _ (hXm hs)]
  change (∫⁻ a in (X : Space → Space) ⁻¹' s, r (X a) ∂μ.withDensity j) = _
  rw [← setLIntegral_map hs hr hXm, hJmap, withDensity_apply _ hs]

/-- Testing the physical mass divergence against a compact scalar test
agrees with testing the Piola transform against the pulled-back test. -/
theorem integral_weakPiola {X : Space ≃ₜ Space} (hX : ContDiff ℝ ∞ (X : Space → Space))
    {ρ w : Space → ℝ} (hw : AEMeasurable w (volume : Measure Space)) (hw₀ : ∀ a, 0 ≤ w a)
    (hpres : MeasurePreserving X (massMeasure w) (massMeasure ρ))
    (hF : ∀ a, IsUnit (fderiv ℝ (X : Space → Space) a)) (u : Space → Space) (φ : ScalarTest) :
    (∫ x, ⟪u x, gradient φ x⟫ ∂massMeasure ρ) =
      ∫ a, ⟪w a • Ring.inverse (fderiv ℝ (X : Space → Space) a) (u (X a)),
        gradient (pullbackScalarTest X hX φ) a⟫ := by
  let d (a : Space) := (w a).toNNReal
  have hd : AEMeasurable d (volume : Measure Space) := measurable_real_toNNReal.comp_aemeasurable hw
  rw [← hpres.integral_comp X.measurableEmbedding (fun x => ⟪u x, gradient φ x⟫)]
  change (∫ a, ⟪u (X a), gradient φ (X a)⟫ ∂volume.withDensity (fun a => d a)) = _
  rw [integral_withDensity_eq_integral_smul₀ hd]
  apply integral_congr_ae
  filter_upwards with a
  rw [gradient_pullbackScalarTest, real_inner_smul_left, adjoint_inner_right]
  simp only [d, NNReal.smul_def, Real.coe_toNNReal _ (hw₀ a), smul_eq_mul]
  let F := fderiv ℝ (X : Space → Space) a
  have h : F (Ring.inverse F (u (X a))) = u (X a) := by
    change (F * Ring.inverse F) (u (X a)) = _
    rw [Ring.mul_inverse_cancel _ (hF a), one_apply_eq_self]
  rw [h]

/-- The weak physical divergence constraint is equivalent to the weak
ordinary divergence constraint after actual Piola transformation. -/
theorem weak_massDivergence_iff_weakPiola {X : Space ≃ₜ Space}
    (hX : ContDiff ℝ ∞ (X : Space → Space)) (hY : ContDiff ℝ ∞ (X.symm : Space → Space))
    {ρ w : Space → ℝ} (hw : AEMeasurable w (volume : Measure Space)) (hw₀ : ∀ a, 0 ≤ w a)
    (hpres : MeasurePreserving X (massMeasure w) (massMeasure ρ))
    (hF : ∀ a, IsUnit (fderiv ℝ (X : Space → Space) a)) (u : Space → Space) :
    (∀ φ : ScalarTest, (∫ x, ⟪u x, gradient φ x⟫ ∂massMeasure ρ) = 0) ↔
      ∀ χ : ScalarTest, (∫ a, ⟪w a • Ring.inverse (fderiv ℝ (X : Space → Space) a) (u (X a)),
        gradient χ a⟫) = 0 := by
  constructor
  · intro h χ
    let φ := pullbackScalarTest X.symm hY χ
    have hEq : pullbackScalarTest X hX φ = χ := by
      ext a
      change χ (X.symm (X a)) = χ a
      rw [X.symm_apply_apply]
    rw [← hEq, ← integral_weakPiola hX hw hw₀ hpres hF u φ]
    exact h φ
  · intro h φ
    rw [integral_weakPiola hX hw hw₀ hpres hF u φ]
    exact h _

end ChaplyginBlowup.Acoustic
