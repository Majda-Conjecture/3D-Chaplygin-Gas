import ChaplyginBlowup.AcousticEnergy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth cutoff on shrinking balls for the finite propagation estimate. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Gluing

private def coneArgument (R speed : ℝ) (center : Space) (t : ℝ) (x : Space) : ℝ :=
  (R-speed*t)^2 - ‖x-center‖^2

def shrinkingBallCutoff (R speed : ℝ) (center : Space) (t : ℝ) (x : Space) : ℝ :=
  expNegInvGlue (coneArgument R speed center t x)

theorem shrinkingBallCutoff_smooth (R speed : ℝ) (center : Space) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => shrinkingBallCutoff R speed center z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × Space => R - speed*z.1) :=
    contDiff_const.sub (contDiff_const.mul contDiff_fst)
  have hX : ContDiff ℝ ∞ (fun z : ℝ × Space => z.2 - center) := contDiff_snd.sub contDiff_const
  exact expNegInvGlue.contDiff.comp ((h.pow 2).sub (hX.norm_sq ℝ))

theorem shrinkingBallCutoff_pos_iff {R speed t : ℝ} {center x : Space} (hr : 0 ≤ R-speed*t) :
    0 < shrinkingBallCutoff R speed center t x ↔ x ∈ Metric.ball center (R-speed*t) := by
  have hPos : 0 < expNegInvGlue (coneArgument R speed center t x) ↔
      0 < coneArgument R speed center t x := by
    refine ⟨fun h => lt_of_not_ge (fun h' => h.ne' (expNegInvGlue.zero_of_nonpos h')),
      expNegInvGlue.pos_of_pos⟩
  rw [shrinkingBallCutoff,hPos,coneArgument,sub_pos,Metric.mem_ball,dist_eq_norm]
  exact sq_lt_sq₀ (norm_nonneg _) hr

private theorem deriv_expNegInvGlue_eq_zero {x : ℝ} (hx : x ≤ 0) :
    deriv expNegInvGlue x = 0 := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  simp only [Polynomial.eval_one,one_mul,expNegInvGlue.zero_of_nonpos hx,mul_zero] at h
  exact h.deriv

theorem shrinkingBallCutoff_hasDerivAt (R speed : ℝ) (center : Space) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => shrinkingBallCutoff R speed center s x)
      (deriv expNegInvGlue (coneArgument R speed center t x) * (-2 * speed * (R-speed*t))) t := by
  have h := (((hasDerivAt_const t R).sub ((hasDerivAt_id t).const_mul speed)).pow 2).sub_const (‖x-center‖^2)
  have hd : HasDerivAt (fun s => coneArgument R speed center s x) (-2 * speed * (R-speed*t)) t :=
    h.congr_deriv (by simp; ring)
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  exact ((hg.differentiable (by simp) _).hasDerivAt).comp t hd

theorem shrinkingBallCutoff_spaceDeriv (R speed : ℝ) (center : Space) (t : ℝ) (x F : Space) :
    fderiv ℝ (shrinkingBallCutoff R speed center t) x F =
      deriv expNegInvGlue (coneArgument R speed center t x) * (-2 * ⟪x-center,F⟫) := by
  have hχ : ContDiff ℝ 1 (shrinkingBallCutoff R speed center t) :=
    ((shrinkingBallCutoff_smooth R speed center).of_le (by simp)).comp
      (contDiff_const.prodMk contDiff_id)
  rw [← (hχ.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hX : HasDerivAt (fun s : ℝ => x+s • F-center) F 0 := by
    simpa only [Pi.add_apply,id_eq,one_smul,zero_add] using
      (((hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id (0:ℝ)).smul_const F)).sub_const center)
  have hd : HasDerivAt (fun s : ℝ => coneArgument R speed center t (x+s • F))
      (-2 * ⟪x-center,F⟫) 0 := by
    have h := (hasDerivAt_const (0:ℝ) ((R-speed*t)^2)).sub hX.norm_sq
    apply h.congr_deriv
    simp only [zero_smul,add_zero,zero_sub]
    ring
  have hg : ContDiff ℝ 1 expNegInvGlue := expNegInvGlue.contDiff
  have h := ((hg.differentiable (by simp) _).hasDerivAt).comp 0 hd
  change deriv (fun s : ℝ => expNegInvGlue (coneArgument R speed center t (x+s • F))) 0 = _
  simpa only [zero_smul,add_zero,Function.comp_def] using h.deriv

set_option maxHeartbeats 1300000 in
/-- The boundary term is nonpositive when the shrinking speed dominates the
physical energy flux. -/
theorem shrinkingBallCutoff_boundary_nonpos {R speed t e : ℝ} {center x F : Space}
    (hr : 0 ≤ R-speed*t) (hF : ‖F‖ ≤ speed*e) :
    deriv (fun s => shrinkingBallCutoff R speed center s x) t * e +
      fderiv ℝ (shrinkingBallCutoff R speed center t) x F ≤ 0 := by
  rw [(shrinkingBallCutoff_hasDerivAt R speed center t x).deriv,
    shrinkingBallCutoff_spaceDeriv]
  let d := deriv expNegInvGlue (coneArgument R speed center t x)
  have hd : 0 ≤ d := expNegInvGlue.monotone.deriv_nonneg
  by_cases h : coneArgument R speed center t x ≤ 0
  · rw [deriv_expNegInvGlue_eq_zero h]
    simp
  have hDist : ‖x-center‖ ≤ R-speed*t := by
    have hSq : ‖x-center‖^2 ≤ (R-speed*t)^2 := by
      have ha : 0 < coneArgument R speed center t x := lt_of_not_ge h
      exact (sub_pos.mp ha).le
    exact (sq_le_sq₀ (norm_nonneg _) hr).mp hSq
  have hprod : ‖x-center‖ * ‖F‖ ≤ (R-speed*t)*(speed*e) :=
    mul_le_mul hDist hF (norm_nonneg _) hr
  have hInner : -⟪x-center,F⟫ ≤ (R-speed*t)*(speed*e) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans hprod)
  have h := mul_le_mul_of_nonneg_left hInner (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)
  change d * (-2*speed*(R-speed*t))*e + d*(-2*⟪x-center,F⟫) ≤ 0
  linarith only [h]

end ChaplyginBlowup.Gluing
