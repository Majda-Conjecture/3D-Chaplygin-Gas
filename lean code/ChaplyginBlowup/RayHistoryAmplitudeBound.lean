import ChaplyginBlowup.Ray
import ChaplyginBlowup.AcousticTimeTestGraph
import ChaplyginBlowup.TimeSobolevCalculus

/-! The history amplitude has a polynomial trace bound from the action.
The right hand side of the amplitude equation reflects the matrix action. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

theorem amplitudeRhs_norm (M : Space →L[ℝ] Space) (m u : Space) :
    ‖amplitudeRhs M m u‖ = ‖M u‖ := by
  by_cases hm : m = 0
  · simp [hm,amplitudeRhs]
  have h : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
  apply (sq_eq_sq₀ (norm_nonneg (amplitudeRhs M m u)) (norm_nonneg (M u))).mp
  rw [amplitudeRhs,norm_add_sq_real,norm_neg,inner_neg_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_comm (M u) m]
  field_simp [h]
  ring

set_option maxHeartbeats 4200000 in
theorem history_amplitude_trace_le {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    {M : ℝ → Space →L[ℝ] Space} {m u du : ℝ → Space}
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ A)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (du t) t)
    (hdu : ContinuousOn du (Icc 0 T))
    (hEq : ∀ t ∈ Icc 0 T, du t = amplitudeRhs (M t) (m t) (u t)) :
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ (1/Real.sqrt T+Real.sqrt T*A)*
      Real.sqrt (∫ t in 0..T, ‖u t‖^2) := by
  have huC : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hVal,hDer,hTrace⟩ := exists_timeTestGraph hT huC hdu hu
  let a := ‖(z : Graph T Space).fst‖
  let b := ‖(z : Graph T Space).snd‖
  have ha : a ≥ 0 := norm_nonneg _
  have hb : b ≥ 0 := norm_nonneg _
  have hV : a^2 = ∫ t in 0..T, ‖u t‖^2 := by
    dsimp only [a]
    rw [hVal]
    exact timeL2_norm_sq_of_ae hT.le (continuousTimeL2_ae huC)
  have hD : b^2 = ∫ t in 0..T, ‖du t‖^2 := by
    dsimp only [b]
    rw [hDer]
    exact timeL2_norm_sq_of_ae hT.le (continuousTimeL2_ae hdu)
  have hbA : b ≤ A*a := by
    apply (sq_le_sq₀ hb (mul_nonneg hA ha)).mp
    rw [hD,mul_pow,hV,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hT.le
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT.le]
      exact hdu.norm.pow 2
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT.le]
      exact (huC.norm.pow 2).const_mul (A^2)
    · intro t ht
      rw [hEq t ht,amplitudeRhs_norm,← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).2
        ((M t).le_of_opNorm_le (hM t ht) (u t))
  have ha' : a = Real.sqrt (∫ t in 0..T, ‖u t‖^2) := by rw [← hV,Real.sqrt_sq ha]
  intro t ht
  let s : Icc (0:ℝ) T := ⟨t,ht⟩
  have h := trace_norm_le hT z
  change ‖trace hT z‖ ≤ a/Real.sqrt T+Real.sqrt T*b at h
  calc
    ‖u t‖ = ‖trace hT z s‖ := congrArg norm (hTrace s).symm
    _ ≤ ‖trace hT z‖ := ContinuousMap.norm_coe_le_norm _ _
    _ ≤ a/Real.sqrt T+Real.sqrt T*b := h
    _ ≤ a/Real.sqrt T+Real.sqrt T*(A*a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hbA (Real.sqrt_nonneg T))
    _ = _ := by rw [← ha',div_eq_mul_inv]; ring

set_option maxHeartbeats 4600000 in
theorem history_amplitude_l2_le {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A)
    {M : ℝ → Space →L[ℝ] Space} {η dη u : ℝ → Space}
    (hM : ∀ t ∈ Icc 0 T, ‖M t‖ ≤ A)
    (hη₀ : η 0 = 0) (hη : ∀ t ∈ Icc 0 T, HasDerivAt η (dη t) t)
    (hdη : ContinuousOn dη (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T))
    (hEq : ∀ t ∈ Icc 0 T, u t = dη t-M t (η t)) :
    (∫ t in 0..T, ‖u t‖^2) ≤ (2+A^2*T^2)*(∫ t in 0..T, ‖dη t‖^2) := by
  have hηc : ContinuousOn η (Icc 0 T) := fun t ht => (hη t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hVal,hDer,hTrace⟩ := exists_timeTestGraph hT hηc hdη hη
  have hFirst : trace hT z (leftEndpoint hT.le) = 0 := (hTrace _).trans hη₀
  have hP := H1_poincare_one_end hT z hFirst
  rw [hVal,hDer,timeL2_norm_sq_of_ae hT.le (continuousTimeL2_ae hηc),
    timeL2_norm_sq_of_ae hT.le (continuousTimeL2_ae hdη)] at hP
  have hN (t : ℝ) (ht : t ∈ Icc 0 T) : ‖u t‖^2 ≤ 2*‖dη t‖^2+2*A^2*‖η t‖^2 := by
    have hm := (M t).le_of_opNorm_le (hM t ht) (η t)
    have hU : ‖u t‖ ≤ ‖dη t‖+A*‖η t‖ := by
      rw [hEq t ht]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl hm)
    have he := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hU
    nlinarith only [he,sq_nonneg (‖dη t‖-A*‖η t‖)]
  have hi : IntervalIntegrable (fun t => 2*‖dη t‖^2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact (hdη.norm.pow 2).const_mul 2
  have hj : IntervalIntegrable (fun t => 2*A^2*‖η t‖^2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact (hηc.norm.pow 2).const_mul (2*A^2)
  have hI : IntervalIntegrable (fun t => ‖u t‖^2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact hu.norm.pow 2
  calc
    _ ≤ ∫ t in 0..T, 2*‖dη t‖^2+2*A^2*‖η t‖^2 :=
      intervalIntegral.integral_mono_on hT.le hI (hi.add hj) hN
    _ = 2*(∫ t in 0..T, ‖dη t‖^2)+2*A^2*(∫ t in 0..T, ‖η t‖^2) := by
      rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      calc
        _ ≤ 2*(∫ t in 0..T, ‖dη t‖^2)+2*A^2*(T^2/2*(∫ t in 0..T, ‖dη t‖^2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2*A^2))
        _ = _ := by ring

end ChaplyginBlowup.Ray
