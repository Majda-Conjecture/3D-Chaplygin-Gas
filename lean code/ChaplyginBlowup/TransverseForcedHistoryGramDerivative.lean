import ChaplyginBlowup.TransverseForcedHistoryTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Differentiate the actual continuous Gram readout to obtain the
forced transverse equation with its original skew term. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Interval Topology
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem hasDerivWithinAt_primitive_of_continuousTrace {T : ℝ}
    (hT : 0 ≤ T) (f : Trace T E) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT (primitiveTrace hT (traceToLp hT f))) (f t) (Icc 0 T) t := by
  let g := traceExtension hT f
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have hEq (s : ℝ) (hs : s ∈ Icc 0 T) :
      traceExtension hT (primitiveTrace hT (traceToLp hT f)) s = ∫ x in 0..s, g x := by
    change primitiveTrace hT (traceToLp hT f) (projIcc 0 T hT s) = _
    rw [projIcc_of_mem hT hs,primitiveTrace_apply]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    have hμ : (volume : Measure ℝ).restrict (Ioc 0 s) ≤ timeMeasure T :=
      Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl
    exact (traceToLp_ae hT f).filter_mono (ae_mono hμ)
  have hD := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ))
    (hg.intervalIntegrable 0 (t:ℝ)) (hg.stronglyMeasurableAtFilter volume (𝓝 (t:ℝ))) hg.continuousAt
  have hAt : g t = f t := by
    change f (projIcc 0 T hT t) = f t
    rw [projIcc_of_mem hT t.property]
  rw [hAt] at hD
  exact hD.hasDerivWithinAt.congr hEq (hEq t t.property)

set_option maxHeartbeats 7000000 in
theorem transverseForcedHistory_gramDerivative
    {T : ℝ} (hT : 0 ≤ T) (F w : TimeL2 T E) (J : TimeL2 T E →L[ℝ] TimeL2 T E)
    (M S : Trace T (E →L[ℝ] E)) (f W : Trace T E) (C : E)
    (hF : F = traceToLp hT f)
    (hw : (w : ℝ → E) =ᵐ[timeMeasure T] traceExtension hT W)
    (hJ : (J w : ℝ → E) =ᵐ[timeMeasure T] fun t => (traceExtension hT S t) (w t))
    (hGram : ∀ t, M t (W t) = C-totalTimeIntegral hT (F-J w)+primitiveTrace hT (F-J w) t)
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => (traceExtension hT M s) (traceExtension hT W s))
      (f t-S t (W t)) (Icc 0 T) t := by
  let B : Trace T E := ⟨fun t => S t (W t),S.continuous.clm_apply W.continuous⟩
  have hB : J w = traceToLp hT B := by
    apply Lp.ext
    filter_upwards [hJ,hw,traceToLp_ae hT B] with s hs hws hBs
    rw [hs,hws,hBs]
    rfl
  have hD : F-J w = traceToLp hT (f-B) := by rw [hF,hB,map_sub]
  have h := (hasDerivWithinAt_primitive_of_continuousTrace hT (f-B) t).const_add
    (C-totalTimeIntegral hT (F-J w))
  rw [← hD] at h
  have hE (s : ℝ) :
      (traceExtension hT M s) (traceExtension hT W s) =
        C-totalTimeIntegral hT (F-J w)+traceExtension hT (primitiveTrace hT (F-J w)) s :=
    hGram (projIcc 0 T hT s)
  exact h.congr (fun s _ => hE s) (hE t)

end ChaplyginBlowup.Ray
