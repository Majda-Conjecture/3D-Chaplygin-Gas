import ChaplyginBlowup.TimeWeakDerivativeZero
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Test identities with an integrable time rate determine the actual
continuous scalar primitive, including at the ends of a closed window. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions ENNReal Interval Topology

namespace ChaplyginBlowup.TimeSobolev

/-- The weak time test identity at (L^1) regularity gives the actual
continuous primitive and its derivative a.e. in the open window. -/
theorem weak_time_scalar_primitive {T : ℝ} (hT : 0 < T) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hw : Integrable w (timeMeasure T))
    (hTest : ∀ χ : 𝓓(timeInterior T, ℝ),
      (∫ t, deriv (χ : ℝ → ℝ) t * u t ∂timeMeasure T) +
        (∫ t, χ t * w t ∂timeMeasure T) = 0) :
    (∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t →
      u t-u s = ∫ r in s..t, w r) ∧
    ∀ᵐ t ∂timeMeasure T, HasDerivAt u (w t) t := by
  let τ := timeMeasure T
  let P (t : ℝ) := ∫ r in 0..t, w r
  have hWI : IntervalIntegrable w volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hw
  have hP : AbsolutelyContinuousOnInterval P 0 T :=
    hWI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hPc : ContinuousOn P (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hP.continuousOn
  have hDeriv : ∀ᵐ t ∂τ, HasDerivAt P (w t) t := by
    filter_upwards [ae_mono Measure.restrict_le_self hWI.ae_hasDerivAt_integral,
      ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
      with t ht htm
    exact ht (by rw [uIcc_of_le hT.le]; exact Ioc_subset_Icc_self htm)
      0 left_mem_uIcc
  have hPTest (χ : 𝓓(timeInterior T, ℝ)) :
      (∫ t, deriv (χ : ℝ → ℝ) t * P t ∂τ) + (∫ t, χ t * w t ∂τ) = 0 := by
    have hχ : AbsolutelyContinuousOnInterval (χ : ℝ → ℝ) 0 T :=
      (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hEnd₀ : χ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (χ.tsupport_subset ht).1.false)
    have hEndT : χ T = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (χ.tsupport_subset ht).2.false)
    have h := hχ.integral_deriv_mul_eq_sub hP
    rw [hEnd₀,hEndT,zero_mul,zero_mul,sub_zero,intervalIntegral.integral_of_le hT.le] at h
    have he : (∫ t, deriv (χ : ℝ → ℝ) t * P t + χ t * deriv P t ∂τ) =
        ∫ t, deriv (χ : ℝ → ℝ) t * P t + χ t * w t ∂τ :=
      integral_congr_ae (hDeriv.mono fun t ht => by
        change deriv (χ : ℝ → ℝ) t * P t + χ t * deriv P t =
          deriv (χ : ℝ → ℝ) t * P t + χ t * w t
        rw [ht.deriv])
    have hD : Continuous (deriv (χ : ℝ → ℝ)) :=
      (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
    have hDP : Integrable (fun t => deriv (χ : ℝ → ℝ) t * P t) τ :=
      ((hD.continuousOn.mul hPc).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hχw : Integrable (fun t => χ t * w t) τ :=
      hw.mul_of_top_right (χ.contDiff.continuous.memLp_of_hasCompactSupport χ.hasCompactSupport)
    rw [← integral_add hDP hχw,← he]
    exact h
  have huI : Integrable u τ := (hu.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hPI : Integrable P τ := (hPc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hZero (χ : 𝓓(timeInterior T, ℝ)) :
      ∫ t, deriv (χ : ℝ → ℝ) t • (u t-P t) ∂τ = 0 := by
    have hd :=
      (χ.contDiff.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
    have hM : MemLp (deriv (χ : ℝ → ℝ)) ∞ τ := hd.memLp_of_hasCompactSupport χ.hasCompactSupport.deriv
    have hdu : Integrable (fun t => deriv (χ : ℝ → ℝ) t * u t) τ := huI.mul_of_top_right hM
    have hdP : Integrable (fun t => deriv (χ : ℝ → ℝ) t * P t) τ := hPI.mul_of_top_right hM
    simp only [smul_eq_mul,mul_sub]
    rw [integral_sub hdu hdP,add_right_cancel ((hTest χ).trans (hPTest χ).symm),sub_self]
  obtain ⟨C,hC⟩ := ae_eq_const_of_weak_time_derivative_zero hT (huI.sub hPI) hZero
  have hEq : Set.EqOn (fun t => u t-P t) (fun _ => C) (Icc 0 T) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne _ (hu.sub hPc) continuousOn_const
    rwa [← restrict_Ioc_eq_restrict_Icc]
  constructor
  · intro s hs t ht hst
    have hSub : P t-P s = ∫ r in s..t, w r := by
      change (∫ r in 0..t, w r) - (∫ r in 0..s, w r) = _
      rw [sub_eq_iff_eq_add,add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hWI.mono_set (by rw [uIcc_of_le hs.1,uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl hs.2))
        (hWI.mono_set (by rw [uIcc_of_le hst,uIcc_of_le hT.le]; exact Icc_subset_Icc hs.1 ht.2))).symm
    linarith only [hSub,hEq hs,hEq ht]
  · have hInner : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
      change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
      rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hDeriv,hInner] with t ht htm
    apply (ht.add_const C).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htm.1 htm.2] with s hs
    have he : u s-P s = C := hEq (Ioo_subset_Icc_self hs)
    show u s = P s+C
    linarith only [he]

end ChaplyginBlowup.TimeSobolev
