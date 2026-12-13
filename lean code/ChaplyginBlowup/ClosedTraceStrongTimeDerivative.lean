import ChaplyginBlowup.TimeSobolevWeak
import ChaplyginBlowup.TimeSobolevCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A continuous right-hand side in the actual weak time graph is the
strong time derivative on the closed interval, including both endpoints. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Distributions Interval

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For the given trace, a continuous representative of its weak time derivative
is its Banach-valued derivative within the closed slab. -/
theorem traceExtension_hasDerivWithinAt_of_weak_time_test {T : ℝ} (hT : 0 < T)
    (U G : Trace T E)
    (hWeak : ∀ φ : 𝓓(timeInterior T, ℝ),
      (∫ t, deriv (φ : ℝ → ℝ) t • traceToLp hT.le U t ∂timeMeasure T) +
        (∫ t, φ t • traceToLp hT.le G t ∂timeMeasure T) = 0)
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT.le U) (G t) (Icc 0 T) (t:ℝ) := by
  let g := traceExtension hT.le G
  have hg : Continuous g := G.continuous.comp continuous_projIcc
  let w : H1 (E := E) T := ⟨WithLp.toLp 2 (traceToLp hT.le U,traceToLp hT.le G),
    mem_H1_of_weak_time_test hT _ _ hWeak⟩
  have hU : traceExtension hT.le (trace hT w) =ᵐ[timeMeasure T] traceExtension hT.le U :=
    (trace_ae_eq hT w).symm.trans (traceToLp_ae hT.le U)
  have hUc : traceExtension hT.le (trace hT w) =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      traceExtension hT.le U := by
    rwa [← restrict_Ioc_eq_restrict_Icc]
  have hTrace (s : Icc (0:ℝ) T) : trace hT w s = U s := by
    have he := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hUc
      ((trace hT w).continuous.comp continuous_projIcc).continuousOn
      (U.continuous.comp continuous_projIcc).continuousOn s.property
    simpa only [traceExtension,projIcc_of_mem _ s.property,Subtype.eta] using he
  have hRep (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) :
      traceExtension hT.le U s = U (leftEndpoint hT.le) + ∫ r in 0..s, g r := by
    let a : Icc (0:ℝ) T := ⟨s,hs⟩
    have hi : (∫ r in 0..s, (traceToLp hT.le G : ℝ → E) r) = ∫ r in 0..s, g r := by
      rw [intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
      apply integral_congr_ae
      exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hs.2) le_rfl)
        (traceToLp_ae hT.le G)
    have h := trace_sub_eq_integral hT w (leftEndpoint hT.le) a hs.1
    change trace hT w a - trace hT w (leftEndpoint hT.le) =
      ∫ r in 0..s, (traceToLp hT.le G : ℝ → E) r at h
    rw [hTrace,hTrace,hi] at h
    rw [show traceExtension hT.le U s = U a by simp only [traceExtension,projIcc_of_mem _ hs,a],
      add_comm]
    exact eq_add_of_sub_eq h
  have hg' := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter (hg.continuousAt (x := (t:ℝ)))
  have h := (hg'.const_add (U (leftEndpoint hT.le))).hasDerivWithinAt.congr_of_mem hRep t.property
  simpa only [g,traceExtension,projIcc_of_mem _ t.property,Subtype.eta] using h

end ChaplyginBlowup.TimeSobolev
