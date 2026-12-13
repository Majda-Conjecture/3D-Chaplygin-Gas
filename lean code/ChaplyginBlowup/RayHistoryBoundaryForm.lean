import ChaplyginBlowup.Equation
import ChaplyginBlowup.RayActivationAlgebra
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual history action gives the symmetric positive endpoint
form used in the activation argument of the ray construction. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

theorem history_endpoint_eq_action {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    {ξ η dξ dη ddξ m : ℝ → Space} {normalForce : ℝ → ℝ}
    (hη₀ : η 0 = 0)
    (hξ : ∀ t ∈ Icc 0 T, HasDerivAt ξ (dξ t) t)
    (hη : ∀ t ∈ Icc 0 T, HasDerivAt η (dη t) t)
    (hdξ : ∀ t ∈ Icc 0 T, HasDerivAt dξ (ddξ t) t)
    (hdη : ContinuousOn dη (Icc 0 T))
    (hODE : ∀ t ∈ Icc 0 T, ddξ t + H t (ξ t) = normalForce t • m t)
    (hTangent : ∀ t ∈ Icc 0 T, ⟪m t,η t⟫ = 0) :
    ⟪dξ T,η T⟫ = ∫ t in 0..T, ⟪dξ t,dη t⟫ - ⟪H t (ξ t),η t⟫ := by
  let B (t : ℝ) := ⟪dξ t,dη t⟫ - ⟪H t (ξ t),η t⟫
  have hD (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun s => ⟪dξ s,η s⟫) (B t) t := by
    rw [uIcc_of_le hT.le] at ht
    have h := congrArg (fun v : Space => ⟪v,η t⟫) (hODE t ht)
    simp only [inner_add_left,real_inner_smul_left,hTangent t ht,mul_zero] at h
    apply ((hdξ t ht).inner ℝ (hη t ht)).congr_deriv
    dsimp only [B]
    linarith only [h]
  have hcξ : ContinuousOn ξ (Icc 0 T) := fun t ht => (hξ t ht).continuousAt.continuousWithinAt
  have hcdξ : ContinuousOn dξ (Icc 0 T) := fun t ht => (hdξ t ht).continuousAt.continuousWithinAt
  have hcη : ContinuousOn η (Icc 0 T) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have hC : ContinuousOn B (Icc 0 T) := (hcdξ.inner hdη).sub ((hH.clm_apply hcξ).inner hcη)
  have hI : IntervalIntegrable B volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT.le]
  simpa only [B,hη₀,inner_zero_right,sub_zero] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI).symm

/-- An endpoint map obtained by integrating the ray ODE has zero kernel
once the moving-plane action is coercive. -/
theorem history_velocity_zero_of_zero_endpoints {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    {η dη ddη m : ℝ → Space} {normalForce : ℝ → ℝ}
    (hη₀ : η 0 = 0) (hηT : η T = 0)
    (hη : ∀ t ∈ Icc 0 T, HasDerivAt η (dη t) t)
    (hdη : ∀ t ∈ Icc 0 T, HasDerivAt dη (ddη t) t)
    (hODE : ∀ t ∈ Icc 0 T, ddη t + H t (η t) = normalForce t • m t)
    (hTangent : ∀ t ∈ Icc 0 T, ⟪m t,η t⟫ = 0)
    (hCoercive : (1/2:ℝ) * (∫ t in 0..T, ‖dη t‖^2) ≤
      ∫ t in 0..T, ⟪dη t,dη t⟫ - ⟪H t (η t),η t⟫) :
    ∀ t ∈ Icc 0 T, dη t = 0 := by
  have hD : ContinuousOn dη (Icc 0 T) :=
    fun t ht => (hdη t ht).continuousAt.continuousWithinAt
  have hAction := history_endpoint_eq_action hT hH hη₀ hη hη hdη hD hODE hTangent
  rw [hηT,inner_zero_right] at hAction
  rw [← hAction] at hCoercive
  have hI : (∫ t in 0..T, ‖dη t‖^2) = 0 := by
    have hPos := intervalIntegral.integral_nonneg hT.le (μ := (volume : Measure ℝ))
      (f := fun t => ‖dη t‖^2) (fun _ _ => sq_nonneg _)
    linarith only [hPos,hCoercive]
  have hc := hD.norm.pow 2
  have hInt : IntervalIntegrable (fun t => ‖dη t‖^2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hT.le]
  have hAE := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (Filter.Eventually.of_forall fun t => sq_nonneg ‖dη t‖) hInt).1 hI
  have hAE' : (fun t => ‖dη t‖^2) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] 0 := by
    rwa [← restrict_Ioc_eq_restrict_Icc]
  intro t ht
  have h := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hAE' hc continuousOn_const ht
  by_contra hne
  have hPos := sq_pos_of_pos (norm_pos_iff.2 hne)
  exact hPos.ne' h

theorem activationEndpoint_det_nonneg {a b d : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + d*y^2) :
    0 ≤ a ∧ 0 ≤ d ∧ b^2 ≤ a*d := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hd : 0 ≤ d := by simpa using h 0 1
  refine ⟨ha,hd,?_⟩
  rcases eq_or_lt_of_le ha with h₀ | h₀
  · have ha' : a = 0 := h₀.symm
    by_contra H
    have hb : b ≠ 0 := by
      intro hz
      simp [ha',hz] at H
    have hh := h (-(d+1)/(2*b)) 1
    rw [ha'] at hh
    have he : (0:ℝ)*(-(d+1)/(2*b))^2 + 2*b*(-(d+1)/(2*b))*1 + d*1^2 = -1 := by
      field_simp [hb]
      ring
    linarith only [hh,he]
  · have hx := h (-b/a) 1
    have hmul := mul_nonneg h₀.le hx
    have he : a*(a*(-b/a)^2 + 2*b*(-b/a)*1 + d*1^2) = a*d-b^2 := by
      field_simp [h₀.ne']
      ring
    linarith only [hmul,he]

end ChaplyginBlowup.Ray
