import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! Bound the full actual Jacobi operator in the trial, retaining the
mass, material-Jacobian, and quadratic-Jacobian terms. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

theorem norm_jacobiCurvature_invSound_le_of_derivative_caps
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {z : SpaceTime} {K V : ℝ}
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v) (hC : c z ≠ 0) (hV : ‖v z‖ ≤ V)
    (hJ : ‖velocityJacobian v z‖ ≤ K) (hDJ : ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K)
    (hMass : |relativeMassResidual (fun y => (c y)⁻¹) v z| ≤ K) :
    ‖jacobiCurvature (fun y => (c y)⁻¹) v z‖ ≤ 2*K^2+K*(1+V) := by
  let U := c ⁻¹' ({0} : Set ℝ)ᶜ
  let ρ (y : SpaceTime) := (c y)⁻¹
  let A := velocityJacobian v
  let γ := relativeMassResidual ρ v z
  have ho : IsOpen U := hc.continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hNonzero (y : SpaceTime) (hy : y ∈ U) : c y ≠ 0 := hy
  have hρ : ContDiffOn ℝ 2 ρ U := hc.contDiffOn.inv hNonzero
  have hρ₀ (y : SpaceTime) (hy : y ∈ U) : ρ y ≠ 0 := inv_ne_zero (hNonzero y hy)
  have hV₀ := (norm_nonneg _).trans hV
  have hK := (norm_nonneg _).trans hJ
  have hDir : ‖((1,v z):SpaceTime)‖ ≤ 1+V := by
    rw [Prod.norm_def,norm_one]
    exact max_le (by linarith only [hV₀]) (by linarith only [hV])
  have hDA : ‖materialDerivative v A z‖ ≤ K*(1+V) :=
    ((fderiv ℝ A z).le_opNorm (1,v z)).trans (mul_le_mul hDJ hDir (norm_nonneg _) hK)
  have hGamma : ‖γ • A z‖ ≤ K*K := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hMass hJ (norm_nonneg _) hK
  have hAA : ‖A z*A z‖ ≤ K*K :=
    (norm_mul_le _ _).trans (mul_le_mul hJ hJ (norm_nonneg _) hK)
  change ‖jacobiCurvature ρ v z‖ ≤ _
  rw [jacobiCurvature_eq_materialDerivative_of_contDiffTwo ho hv.contDiffOn hρ hρ₀ (show z ∈ U from hC)]
  calc
    _ ≤ ‖γ • A z‖+‖materialDerivative v A z+A z*A z‖ := norm_sub_le _ _
    _ ≤ K*K+(K*(1+V)+K*K) :=
      add_le_add hGamma ((norm_add_le _ _).trans (add_le_add hDA hAA))
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
