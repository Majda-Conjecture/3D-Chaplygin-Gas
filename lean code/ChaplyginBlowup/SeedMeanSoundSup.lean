import ChaplyginBlowup.SeedMeanPressureGradient
import ChaplyginBlowup.SoundSpeedHomogeneousAgmon

/-! The homogeneous Agmon inequality for cσ yields the quadratic
supremum bound of the scalar mean on a spatial slice. -/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Sobolev

theorem seedMean_scalar_sup_le {c σ : Space → ℝ}
    (hc : ContDiff ℝ ∞ c) (hσ : ContDiff ℝ ∞ σ) (hSupp : HasCompactSupport σ)
    (hc₀ : ∀ x, 1/2 ≤ c x) {μ C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hGrad : SpatialGevreyL2 (gradient (fun x => c x*σ x)) (C*μ^2) R)
    (x : Space) :
    ‖σ x‖ ≤ (12*Real.sqrt agmonSphereCost*(C*(1+R)))*μ^2 := by
  let f (y : Space) := c y*σ y
  let p (y : Space) := 1+f y
  let A := C*(1+R)*μ^2
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC (by linarith)) (sq_nonneg μ)
  have hf : ContDiff ℝ ∞ f := hc.mul hσ
  have hp : ContDiff ℝ ∞ p := contDiff_const.add hf
  have hz : (fun y => p y-1) = f := by
    funext y
    change 1+f y-1 = f y
    ring
  have hP : HasCompactSupport (fun y => p y-1) := by
    rw [hz]
    exact hSupp.mul_left (f := c)
  have hG : gradient p = gradient f := by
    funext y
    apply ext_inner_right ℝ
    intro d
    rw [inner_gradient_left,inner_gradient_left,
      show fderiv ℝ p y = fderiv ℝ f y from
        (((hf.differentiable (by simp)) y).hasFDerivAt.const_add (1:ℝ)).fderiv]
  have h₀ : MemLp (gradient p) 2 (volume : Measure Space) ∧ lpNorm (gradient p) 2 volume ≤ A := by
    rw [hG]
    have h := hGrad []
    simp only [List.map_nil,orderedDerivative,List.length_nil,pow_zero,one_pow,Nat.factorial_zero,
      Nat.cast_one,mul_one] at h
    exact ⟨h.1,h.2.trans (by dsimp only [A]; nlinarith only [mul_nonneg (mul_nonneg hC hR) (sq_nonneg μ)])⟩
  have h₁ (i : Fin 3) : let D := orderedDerivative [axis i] (gradient p)
      MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ A := by
    rw [hG]
    have h := hGrad [i]
    simp only [List.map_cons,List.map_nil,List.length_singleton,pow_one,Nat.factorial_one,
      Nat.cast_one,one_pow,mul_one] at h
    exact ⟨h.1,h.2.trans (by dsimp only [A]; nlinarith only [mul_nonneg hC (sq_nonneg μ)])⟩
  have h := soundSpeed_homogeneousAgmon_of_gradient hp hP hA hA h₀.1 h₀.2 h₁ x
  rw [show p x-1 = f x from congrFun hz x,← pow_two,Real.sqrt_sq hA] at h
  have hL : (1/2:ℝ)*‖σ x‖ ≤ ‖f x‖ := by
    change _ ≤ ‖c x*σ x‖
    rw [norm_mul,Real.norm_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (hc₀ x))]
    exact mul_le_mul_of_nonneg_right (hc₀ x) (norm_nonneg _)
  dsimp only [A] at h
  nlinarith only [hL.trans h]

end ChaplyginBlowup.Seed
