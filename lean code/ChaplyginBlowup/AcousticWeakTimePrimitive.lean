import ChaplyginBlowup.TimeWeakCauchyTrace
import ChaplyginBlowup.TimeSobolevCalculus
import ChaplyginBlowup.TimeZeroEndpoint
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Integrating a scalar spatial pairing of the acoustic equation in time. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Distributions

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1400000 in
theorem acoustic_pairing_sub_eq_integral {T : ℝ} (hT : 0 < T)
    (U : Trace T ℝ) (G : TimeL2 T ℝ)
    (hWeak : ∀ (χ χ' : ℝ → ℝ),
      (∀ t ∈ Icc 0 T, HasDerivAt χ (χ' t) t) → ContinuousOn χ' (Icc 0 T) → χ T = 0 →
      (∫ t, χ' t * traceExtension hT.le U t ∂timeMeasure T) +
        (∫ t, χ t * G t ∂timeMeasure T) + χ 0 * U (leftEndpoint hT.le) = 0)
    (t : Icc 0 T) :
    U t - U (leftEndpoint hT.le) = ∫ s in 0..(t : ℝ), G s := by
  let x := U (leftEndpoint hT.le)
  let D := traceToLp hT.le U
  have hRep : (D : ℝ → ℝ) =ᵐ[timeMeasure T] traceExtension hT.le U := traceToLp_ae hT.le U
  have hInt (χ : ℝ → ℝ) : (∫ s, χ s * D s ∂timeMeasure T) =
      ∫ s, χ s * traceExtension hT.le U s ∂timeMeasure T :=
    integral_congr_ae (hRep.mono fun s hs => congrArg (χ s * ·) hs)
  have hTests (χ : 𝓓(timeInterior T, ℝ)) :
      (∫ s, deriv (χ : ℝ → ℝ) s • D s ∂timeMeasure T) +
        (∫ s, χ s • G s ∂timeMeasure T) = 0 := by
    have hT₀ : χ T = 0 := Function.notMem_support.mp (fun h =>
      (not_lt_of_ge (le_refl T)) ((χ.tsupport_subset (subset_tsupport _ h)).2))
    have h₀ : χ 0 = 0 := Function.notMem_support.mp (fun h =>
      (lt_irrefl 0) ((χ.tsupport_subset (subset_tsupport _ h)).1))
    have hχ : ContDiff ℝ 1 (χ : ℝ → ℝ) := χ.contDiff.of_le (by simp)
    simp only [smul_eq_mul,hInt]
    simpa only [h₀,zero_mul,add_zero] using
      hWeak χ (deriv χ) (fun s _ => (hχ.differentiable one_ne_zero s).hasDerivAt)
        hχ.continuous_deriv_one.continuousOn hT₀
  have hAff : (∫ s, (-(1/T):ℝ) • D s ∂timeMeasure T) +
      (∫ s, (1-s/T:ℝ) • G s ∂timeMeasure T) + x = 0 := by
    simp only [smul_eq_mul,hInt]
    simpa only [x,zero_div,sub_zero,one_mul] using
      hWeak (fun s => 1-s/T) (fun _ => -(1/T)) (fun s _ => hasDerivAt_affine_time_test T s)
        continuousOn_const (by simp [hT.ne'])
  obtain ⟨w,hw,h₀⟩ := exists_H1_trace_of_weakCauchy_tests hT D G x hTests hAff
  have hAE : traceExtension hT.le (trace hT w) =ᵐ[timeMeasure T] traceExtension hT.le U := by
    have htof := trace_ae_eq hT w
    rw [hw] at htof
    exact htof.symm.trans hRep
  have hOn : traceExtension hT.le (trace hT w) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      traceExtension hT.le U := by
    rwa [← restrict_Ioc_eq_restrict_Icc]
  have hEval := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hOn
    ((trace hT w).continuous.comp continuous_projIcc).continuousOn
    (U.continuous.comp continuous_projIcc).continuousOn t.property
  have hv : trace hT w t = U t := by
    simpa only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta] using hEval
  have h := trace_sub_eq_integral hT w (leftEndpoint hT.le) t t.property.1
  rw [hv,h₀,hw] at h
  exact h

end ChaplyginBlowup.Acoustic
