import ChaplyginBlowup.RayGeometryScales
import ChaplyginBlowup.Equation
import Mathlib.Analysis.Normed.Operator.Basic

/-! Restore the compression scale and the transverse label propagator
from estimates in physical coordinates. -/

noncomputable section

open Set ContinuousLinearMap

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 7500000 in
theorem target_compression_scale {h a ε σ x_old x_target H : ℝ} (hh : 0 < h)
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hσ : 0 < σ) (hx : 0 < x_old) (hy : 0 < x_target)
    (hShear : h = a/ε^2) (hTilt : 1/2 ≤ σ^2*x_old^2)
    (hHeight : a/(2*ε^2) ≤ H) :
    Real.sqrt h/(40*x_old*x_target) ≤ H*ε/(10*(x_target/σ)) := by
  have ha₀ : 0 < a := by linarith only [ha]
  have hSq : (a/ε)^2 = a*h := by rw [hShear,div_pow,← mul_div_assoc,pow_two]
  have hRes : Real.sqrt h/2 ≤ (a/ε)*σ*x_old := by
    apply (sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      (by positivity : 0 ≤ (a/ε)*σ*x_old)).mp
    rw [div_pow,Real.sq_sqrt hh.le,mul_pow,mul_pow,hSq]
    have hA : h/2 ≤ a*h := by
      nlinarith only [mul_le_mul_of_nonneg_right ha hh.le]
    have hu := mul_le_mul hA hTilt (by norm_num : (0:ℝ) ≤ 1/2) (mul_nonneg ha₀.le hh.le)
    nlinarith only [hu]
  have hScale : (a/ε)*σ/(20*x_target) ≤ H*ε/(10*(x_target/σ)) := by
    have hPos : 0 < 10*(x_target/σ) := by positivity
    apply (le_div_iff₀ hPos).2
    have h₁ := mul_le_mul_of_nonneg_right hHeight hε.le
    have hEq : (a/ε)*σ/(20*x_target)*(10*(x_target/σ)) = (a/(2*ε^2))*ε := by
      field_simp [hε.ne',hσ.ne',hy.ne']
      <;> ring
    exact hEq.symm ▸ h₁
  refine le_trans ?_ hScale
  have h₂ := div_le_div_of_nonneg_right hRes (by positivity : 0 ≤ 20*x_old*x_target)
  calc
    _ = Real.sqrt h/2/(20*x_old*x_target) := by ring
    _ ≤ (a/ε)*σ*x_old/(20*x_old*x_target) := h₂
    _ = _ := by field_simp [hx.ne',hy.ne']

theorem transverse_label_propagator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Set ℝ}
    (F : ℝ → Space ≃L[ℝ] Space) (R : E →ₗᵢ[ℝ] Space)
    (a : ℝ → E) (u : ℝ → Space) (g : ℝ → ℝ)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hF : ∀ t ∈ J, ‖(F t : Space →L[ℝ] Space)‖ ≤ K ∧
      ‖((F t).symm : Space →L[ℝ] Space)‖ ≤ K)
    (hg : ∀ t ∈ J, 0 < g t) (hU : ∀ t ∈ J, u t = F t (R (a t)))
    (hProp : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ‖u t‖ ≤ C*(g t/g s)*‖u s‖) :
    ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ‖a t‖ ≤ (K^2*C)*(g t/g s)*‖a s‖ := by
  intro s hs t ht hst
  have hInv : (F t).symm (u t) = R (a t) := by rw [hU t ht,ContinuousLinearEquiv.symm_apply_apply]
  have hm : ‖a t‖ ≤ K*‖u t‖ := by
    have h := ((F t).symm : Space →L[ℝ] Space).le_of_opNorm_le (hF t ht).2 (u t)
    simpa only [ContinuousLinearEquiv.coe_coe,hInv,LinearIsometry.norm_map] using h
  have h₀ : ‖u s‖ ≤ K*‖a s‖ := by
    rw [hU s hs]
    simpa only [ContinuousLinearEquiv.coe_coe,LinearIsometry.norm_map] using
      (F s : Space →L[ℝ] Space).le_of_opNorm_le (hF s hs).1 (R (a s))
  have hRatio : 0 ≤ C*(g t/g s) := mul_nonneg hC (div_nonneg (hg t ht).le (hg s hs).le)
  calc
    _ ≤ K*‖u t‖ := hm
    _ ≤ K*(C*(g t/g s)*‖u s‖) := mul_le_mul_of_nonneg_left (hProp s hs t ht hst) hK
    _ ≤ K*(C*(g t/g s)*(K*‖a s‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hRatio) hK
    _ = _ := by ring

end ChaplyginBlowup.Ray
