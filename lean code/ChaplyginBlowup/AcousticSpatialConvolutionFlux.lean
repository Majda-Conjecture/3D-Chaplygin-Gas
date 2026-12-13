import ChaplyginBlowup.SpatialSmoothL2
import ChaplyginBlowup.NewtonianPoisson

/-! The true spatial derivatives of convolutions of locally integrable
rates. The divergence uses the original observation gradient of the kernel. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Convolution RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic Helmholtz Newtonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem spatialConvolution_smooth_of_locallyIntegrable (κ : ScalarTest)
    {u : Space → E} (hu : LocallyIntegrable u volume) : ContDiff ℝ ∞ (spatialConvolution κ u) :=
  κ.hasCompactSupport.contDiff_convolution_right _ hu κ.contDiff

/-- A fixed compact kernel turns the ordinary spatial (L^1) size of a
rate into a pointwise bound, as used in the closed-time energy integrals. -/
theorem spatialConvolution_norm_le_of_integrable (κ : ScalarTest)
    {u : Space → E} (hu : Integrable u volume) {M : ℝ} (hM : ∀ x, ‖κ x‖ ≤ M) (x : Space) :
    ‖spatialConvolution κ u x‖ ≤ M * ∫ y, ‖u y‖ := by
  change ‖∫ y, κ (x-y) • u y‖ ≤ _
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hu.norm.const_mul M)
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

/-- The genuine observation derivative of the pure spatial convolution,
also for fields whose slices are only locally integrable. -/
theorem spatialConvolution_fderiv_of_locallyIntegrable (κ : ScalarTest)
    {u : Space → E} (hu : LocallyIntegrable u volume) (x e : Space) :
    fderiv ℝ (spatialConvolution κ u) x e =
      ∫ y, fderiv ℝ (κ : Space → ℝ) (x-y) e • u y := by
  let B := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
  let h₁ : ContDiff ℝ 1 (κ : Space → ℝ) := κ.contDiff.of_le (by simp)
  have hd : HasFDerivAt (u ⋆[B,volume] κ)
      ((u ⋆[B.precompR Space,volume] fderiv ℝ (κ : Space → ℝ)) x) x :=
    κ.hasCompactSupport.hasFDerivAt_convolution_right B hu h₁ x
  change fderiv ℝ (u ⋆[B,volume] κ) x e = _
  rw [hd.fderiv]
  exact convolution_precompR_apply B hu (κ.hasCompactSupport.fderiv ℝ) (h₁.continuous_fderiv (by simp)) x e

/-- The actual convolved pressure flux has divergence given by convolution
against the observation gradient. -/
theorem divergence_spatialConvolution_eq_of_locallyIntegrable (κ : ScalarTest)
    {u : Space → Space} (hu : LocallyIntegrable u volume) (x : Space) :
    divergence (spatialConvolution κ u) x = ∫ y, ⟪u y,gradient κ (x-y)⟫ := by
  let k (i : Fin 3) (z : Space) := fderiv ℝ (κ : Space → ℝ) z (axis i)
  let f (i : Fin 3) (y : Space) := k i (x-y) • u y
  let L (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  have hi (i : Fin 3) : Integrable (f i) volume :=
    (κ.hasCompactSupport.fderiv_apply ℝ (axis i)).convolutionExists_right
      (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space).flip hu
      ((κ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const) x
  have hD (i : Fin 3) : fderiv ℝ (spatialConvolution κ u) x (axis i) i = ∫ y, L i (f i y) := by
    rw [spatialConvolution_fderiv_of_locallyIntegrable κ hu]
    exact ((L i).integral_comp_comm (hi i)).symm
  simp only [divergence,hD]
  rw [← integral_finsetSum Finset.univ (fun i _ => (L i).integrable_comp (hi i))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [PiLp.inner_apply,Real.inner_apply,L,f,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have he : k i (x-y) = gradient κ (x-y) i := by
    rw [← inner_axis,inner_gradient_left]
  rw [he,mul_comm]
  rfl

end ChaplyginBlowup
