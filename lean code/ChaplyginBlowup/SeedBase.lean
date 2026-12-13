import ChaplyginBlowup.VectorPotential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The matrix and compactly supported velocity field for the background flow. Coordinate indices start at zero. -/
noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace ChaplyginBlowup.Seed

def baseMatrix (X : ℝ) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).smulRight !₂[1, 0, (X^2)⁻¹]

@[simp] theorem base_apply (X : ℝ) (x : Space) :
    baseMatrix X x = (x 1) • (!₂[1, 0, (X^2)⁻¹] : Space) := rfl

theorem base_square_zero (X : ℝ) (x : Space) : baseMatrix X (baseMatrix X x) = 0 := by
  simp [base_apply]

theorem base_trace (X : ℝ) : LinearMap.trace ℝ Space (baseMatrix X).toLinearMap = 0 := by
  rw [← VectorPotential.coordinateTrace_eq_linearTrace]
  norm_num [VectorPotential.coordinateTrace, Fin.sum_univ_three, base_apply,
    PiLp.smul_apply, show (1 : Fin 3) ≠ 2 by decide]

theorem curl_base_matrix (X : ℝ) (x : Space) :
    curl (baseMatrix X) x = !₂[(X^2)⁻¹, 0, -1] := by
  rw [curl, (baseMatrix X).fderiv]
  ext i
  fin_cases i <;> norm_num [base_apply, axis, PiLp.smul_apply, show (1 : Fin 3) ≠ 2 by decide]
  all_goals rfl

theorem base_center {χ : Space → ℝ} (hχ : χ =ᶠ[𝓝 (0:Space)] 1) (X : ℝ) :
    fderiv ℝ (VectorPotential.localized χ (baseMatrix X)) 0 = baseMatrix X ∧
      curl (VectorPotential.localized χ (baseMatrix X)) 0 = !₂[(X^2)⁻¹, 0, -1] := by
  have hloc : VectorPotential.localized χ (baseMatrix X) =ᶠ[𝓝 (0:Space)] (baseMatrix X : Space → Space) :=
    hχ.eventually_nhds.mono (fun _ he => VectorPotential.localized_eq_linear he (base_trace X))
  refine ⟨hloc.fderiv_eq.trans (baseMatrix X).fderiv, ?_⟩
  calc
    _ = curl (baseMatrix X) 0 := by simp only [curl, hloc.fderiv_eq]
    _ = _ := curl_base_matrix X 0

/-- For each X, construct a smooth, compactly supported, divergence-free initial velocity with nonzero vorticity.
Only smoothness of the cutoff is used here. -/
theorem exists_base_field (X : ℝ) :
    ∃ v : Space → Space, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
      (∀ x, divergence v x = 0) ∧ (∀ x, v (-x) = -v x) ∧
      fderiv ℝ v 0 = baseMatrix X ∧ curl v 0 = !₂[(X^2)⁻¹, 0, -1] := by
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩
  have hone : (χ : Space → ℝ) =ᶠ[𝓝 (0 : Space)] 1 :=
    χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self χ.rIn_pos)
  exact ⟨VectorPotential.localized χ (baseMatrix X),
    VectorPotential.localized_smooth χ.contDiff _, VectorPotential.localized_compact χ.hasCompactSupport _,
    VectorPotential.localized_divergence χ.contDiff _, VectorPotential.localized_odd χ.contDiff χ.neg _,
    base_center hone X⟩

end ChaplyginBlowup.Seed
