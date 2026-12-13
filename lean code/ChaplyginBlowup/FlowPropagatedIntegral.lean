import ChaplyginBlowup.L2SliceIntegralNorm
import ChaplyginBlowup.MomentumTime

/-! The variation of constants after integration in the physical label.
One uniform bound on the actual two-time propagator suffices. The
time integral of the source norm is retained. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal Interval

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5700000 in
theorem lpNorm_propagated_intervalIntegral {ν : Measure Space} [SFinite ν] [IsSeparable ν]
    (a b : ℝ) {F : SpaceTime → E} {P : SpaceTime → E →L[ℝ] E}
    {K : ℝ} (hK : 0 ≤ K)
    (hP : AEStronglyMeasurable P ((volume.restrict (uIcc a b)).prod ν))
    (hBound : ∀ z : SpaceTime, z.1 ∈ uIcc a b → ‖P z‖ ≤ K)
    (hF : MemLp F 2 ((volume.restrict (uIcc a b)).prod ν)) :
    MemLp (fun x => ∫ t in a..b, P (t,x) (F (t,x))) 2 ν ∧
      lpNorm (fun x => ∫ t in a..b, P (t,x) (F (t,x))) 2 ν ≤
        K*∫ t in uIcc a b, lpNorm (fun x => F (t,x)) 2 ν := by
  let μ : Measure ℝ := volume.restrict (uIcc a b)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_ne_top
  let G (z : SpaceTime) := P z (F z)
  have hTime : ∀ᵐ t ∂μ, t ∈ uIcc a b :=
    ae_restrict_mem measurableSet_Icc
  have hPae : ∀ᵐ z ∂μ.prod ν, ‖P z‖ ≤ K := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hTime] with z hz
    exact hBound z hz
  have hG : MemLp G 2 (μ.prod ν) := by
    apply (hF.const_smul K).of_le
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hP.prodMk hF.1))
    filter_upwards [hPae] with z hz
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hK]
    exact ((P z).le_opNorm (F z)).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  obtain ⟨hI,hL⟩ := lpNorm_integral_le_normSlice_integral hG
  have hLP :
      (∫ t, lpNorm (fun x => G (t,x)) 2 ν ∂μ) ≤ K*∫ t, lpNorm (fun x => F (t,x)) 2 ν ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_lpNorm_slice hG) ((integrable_lpNorm_slice hF).const_mul K)
    have hs : ∀ᵐ t ∂μ, MemLp (fun x => F (t,x)) 2 ν := by
      have hSq := (memLp_two_iff_integrable_sq_norm hF.1).mp hF
      filter_upwards [hF.1.prodMk_left,hSq.prod_right_ae] with t hm hi
      exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
    filter_upwards [hTime,hs] with t ht hf
    have hb (x : Space) : ‖G (t,x)‖ ≤ ((K • fun x => ‖F (t,x)‖) : Space → ℝ) x :=
      ((P (t,x)).le_opNorm (F (t,x))).trans
        (mul_le_mul_of_nonneg_right (hBound (t,x) ht) (norm_nonneg _))
    exact (lpNorm_mono_real (hf.norm.const_smul K) hb).trans_eq (by
      rw [lpNorm_const_smul]
      change ‖K‖*lpNorm (fun x => ‖F (t,x)‖) 2 ν = K*lpNorm (fun x => F (t,x)) 2 ν
      rw [Real.norm_of_nonneg hK,lpNorm_norm hf.1])
  have hEq (s t : ℝ) (hst : s ≤ t) (x : Space) :
      (∫ r in s..t, G (r,x)) = ∫ r in uIcc s t, G (r,x) := by
    rw [intervalIntegral.integral_of_le hst, uIcc_of_le hst,integral_Icc_eq_integral_Ioc]
  rcases le_total a b with hab | hba
  · have he : (fun x => ∫ r in a..b, P (r,x) (F (r,x))) = fun x => ∫ r, G (r,x) ∂μ :=
      funext (hEq a b hab)
    rw [he]
    exact ⟨hI,hL.trans hLP⟩
  · have hR : (fun x => ∫ r in a..b, G (r,x)) = fun x => -(∫ r, G (r,x) ∂μ) := by
      funext x
      rw [intervalIntegral.integral_symm b a,hEq b a hba,uIcc_comm b a] <;> rfl
    change MemLp (fun x => ∫ r in a..b, G (r,x)) 2 ν ∧
      lpNorm (fun x => ∫ r in a..b, G (r,x)) 2 ν ≤ _
    rw [hR,lpNorm_fun_neg]
    exact ⟨hI.neg,hL.trans hLP⟩

end ChaplyginBlowup.Acoustic
