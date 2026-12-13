import ChaplyginBlowup.LinearEvolutionAngularAverage

/-! The actual prescribed-data solution preserves the angular period.
Its angle average is zero for zero-mean inputs, on the same trace. -/

noncomputable section

open Set Function
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.Angle ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 ≤ T} {B : Trace T (E →L[ℝ] E)}

set_option maxHeartbeats 8500000 in
theorem forcedTrace_periodic_of_prescribedData (U : Evolution T hT B) (s : Icc (0:ℝ) T)
    {C K P : ℝ} (f W : ℝ → Trace T E) (a : ℝ → E)
    (hHistory : 0 < (s:ℝ) → ∀ (u g : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 u) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 u)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 B) u+g) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp s.property.1 g‖)
    (hf : Periodic f P) (ha : Periodic a P)
    (hMean : 0 < (s:ℝ) → ∀ θ, totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W θ))) = (s:ℝ) • a θ)
    (hInit : (s:ℝ) = 0 → ∀ θ, W θ s = a θ)
    (hRate : ∀ θ (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (W θ))
      (B t (W θ t)+f θ t) (Icc 0 T) (t:ℝ)) : Periodic W P := by
  intro θ
  apply U.forcedTrace_eq_of_prescribedData s (f θ) (W (θ+P)) (W θ) (a θ) hHistory
  · intro hs
    simpa only [ha θ] using hMean hs (θ+P)
  · exact fun hs => hMean hs θ
  · intro hs
    simpa only [ha θ] using hInit hs (θ+P)
  · exact fun hs => hInit hs θ
  · intro t
    simpa only [hf θ] using hRate (θ+P) t
  · exact hRate θ

set_option maxHeartbeats 7300000 in
theorem forcedTrace_average_eq_zero_of_zero_mean_data (U : Evolution T hT B) (s : Icc (0:ℝ) T)
    {C K : ℝ} (P : ℝ) (f W : ℝ → Trace T E) (a : ℝ → E)
    (hHistory : 0 < (s:ℝ) → ∀ (u g : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 u) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 u)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 B) u+g) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp s.property.1 g‖)
    (hf : Continuous f) (hW : Continuous W) (hfMean : averageOf P f = 0) (haMean : averageOf P a = 0)
    (hMean : 0 < (s:ℝ) → ∀ θ, totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W θ))) = (s:ℝ) • a θ)
    (hInit : (s:ℝ) = 0 → ∀ θ, W θ s = a θ)
    (hRate : ∀ θ (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (W θ))
      (B t (W θ t)+f θ t) (Icc 0 T) (t:ℝ)) : averageOf P W = 0 := by
  obtain ⟨h1,h2,h3⟩ := U.forcedTrace_average_prescribedData s P f W a hf hW hMean hInit hRate
  refine U.forcedTrace_eq_zero_of_zero_prescribedData s (averageOf P W) hHistory ?_ ?_ ?_
  · simpa only [haMean,smul_zero] using h1
  · simpa only [haMean] using h2
  · simpa only [hfMean,ContinuousMap.zero_apply,add_zero] using h3

end EulerLinearDuhamel.Evolution
