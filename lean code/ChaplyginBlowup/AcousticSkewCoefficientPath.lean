import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.SpatialCoefficientTimeContinuity
import ChaplyginBlowup.LagrangianMassTransport
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The matrix and residual in the weak acoustics are those of the
original physical background. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

theorem acousticSkew_memLp {v : ℝ → Space → Space} {K : ℝ≥0} (t : ℝ)
    (hv : ContDiff ℝ 1 (v t)) (hK : ∀ x, ‖fderiv ℝ (v t) x‖ ≤ K) :
    MemLp (fun x => velocitySkew (Function.uncurry v) (t,x)) ⊤ (volume : Measure Space) := by
  have hJ : Continuous (fun x => velocityJacobian (Function.uncurry v) (t,x)) :=
    hv.continuous_fderiv one_ne_zero
  have hO : Continuous (fun x => velocitySkew (Function.uncurry v) (t,x)) :=
    hJ.sub ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp hJ)
  exact memLp_top_of_bound hO.aestronglyMeasurable (2*(K:ℝ))
    (Eventually.of_forall fun x => (velocitySkew_norm (Function.uncurry v) (t,x)).trans
      (mul_le_mul_of_nonneg_left (hK x) (by norm_num)))

theorem acousticSkew_lipschitzOn {v : ℝ → Space → Space} {I : Set ℝ}
    (hΩ : ∀ t, MemLp (fun x => velocitySkew (Function.uncurry v) (t,x)) ⊤ (volume : Measure Space))
    {L : ℝ≥0}
    (hL : ∀ t ∈ I, ∀ s ∈ I, ∀ x, ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ L*dist t s) :
    LipschitzOnWith (2*L) (fun t => spatialCoefficientL2 (hΩ t)) I := by
  apply spatialCoefficientL2_lipschitzOn hΩ
  intro t ht s hs
  filter_upwards with x
  let A := fderiv ℝ (v t) x
  let B := fderiv ℝ (v s) x
  have hAB : A-A.adjoint-(B-B.adjoint) = (A-B)-(A-B).adjoint := by
    rw [map_sub]
    abel
  change ‖A-A.adjoint-(B-B.adjoint)‖ ≤ ↑(2*L)*dist t s
  rw [hAB]
  calc
    _ ≤ ‖A-B‖+‖(A-B).adjoint‖ := norm_sub_le _ _
    _ = 2*‖A-B‖ := by rw [(ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map,two_mul]
    _ ≤ _ := by
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hL t ht s hs x) (by norm_num)

theorem fderiv_inv_sound_apply {c : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (h₀ : c z ≠ 0) (d : SpaceTime) :
    fderiv ℝ (fun y => (c y)⁻¹) z d = -(c z^2)⁻¹ * fderiv ℝ c z d := by
  have h := (hasFDerivAt_inv h₀).comp z hc.hasFDerivAt
  change fderiv ℝ ((fun x : ℝ => x⁻¹) ∘ c) z d = _
  rw [h.fderiv,comp_apply,toSpanSingleton_apply,smul_eq_mul,mul_comm]

theorem materialDerivative_inv_sound {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (h₀ : c z ≠ 0) :
    materialDerivative v (fun y => (c y)⁻¹) z =
      -(c z^2)⁻¹ * materialDerivative v c z :=
  fderiv_inv_sound_apply hc h₀ (1,v z)

theorem relativeMassResidual_inv_sound {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (h₀ : c z ≠ 0) :
    relativeMassResidual (fun y => (c y)⁻¹) v z =
      spatialDivergence v z-materialDerivative v c z/c z := by
  rw [relativeMassResidual,materialDerivative_inv_sound hc h₀]
  field_simp [h₀] <;> ring

end ChaplyginBlowup.Acoustic
