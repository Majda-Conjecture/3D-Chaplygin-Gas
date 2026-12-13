import ChaplyginBlowup.LinearEvolutionFrozenTraceDifference
import ChaplyginBlowup.TransversePrescribedHistoryRestriction

/-! The same normalized trace is determined by the physical source and
the prescribed historical mean or zero-history initial value. -/

noncomputable section

open Set
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 ≤ T} {B : Trace T (E →L[ℝ] E)}

set_option maxHeartbeats 8700000 in
theorem forcedTrace_eq_of_prescribedData (U : Evolution T hT B) (s : Icc (0:ℝ) T)
    {C K : ℝ} (f W₁ W₂ : Trace T E) (a : E)
    (hHistory : 0 < (s:ℝ) → ∀ (u g : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 u) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 u)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 B) u+g) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp s.property.1 g‖)
    (hMean₁ : 0 < (s:ℝ) → totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 W₁)) = (s:ℝ) • a)
    (hMean₂ : 0 < (s:ℝ) → totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 W₂)) = (s:ℝ) • a)
    (hInit₁ : (s:ℝ) = 0 → W₁ s = a) (hInit₂ : (s:ℝ) = 0 → W₂ s = a)
    (hRate₁ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₁) (B t (W₁ t)+f t) (Icc 0 T) (t:ℝ))
    (hRate₂ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₂) (B t (W₂ t)+f t) (Icc 0 T) (t:ℝ)) :
    W₁ = W₂ := by
  apply U.forcedTrace_eq_of_value f W₁ W₂ s _ hRate₁ hRate₂
  obtain hs | hs := s.property.1.eq_or_lt
  · exact (hInit₁ hs.symm).trans (hInit₂ hs.symm).symm
  · let V := W₂-W₁
    let Z := restrictTrace s.property.2 V
    have hZero : totalTimeIntegral s.property.1 (traceToLp s.property.1 Z) = (s:ℝ) • (0:E) := by
      simpa only [one_smul,sub_self] using
        totalTimeIntegral_restricted_frozenDifference s.property.1 s.property.2 W₁ W₂ a a 1 (hMean₁ hs) (hMean₂ hs)
    have hRate (t : Icc (0:ℝ) T) : HasDerivWithinAt (traceExtension hT V)
        ((traceClmApply T B V+0) t) (Icc 0 T) (t:ℝ) := by
      have h := hasDerivWithinAt_frozenDifference B B f f W₁ W₂ 1 hRate₁ hRate₂ t
      simpa only [one_smul,sub_self,map_zero,zero_apply,zero_add,
        ContinuousMap.add_apply,ContinuousMap.zero_apply,traceClmApply_apply,V] using h
    have hShort (t : Icc (0:ℝ) (s:ℝ)) : HasDerivWithinAt (traceExtension s.property.1 Z)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 B) Z+0) t) (Icc 0 (s:ℝ)) (t:ℝ) := by
      simpa only [map_zero] using
        hasDerivWithinAt_restrictTrace_forced s.property.1 s.property.2 B V 0 hRate t
    have hZ : Z = 0 := norm_le_zero_iff.mp (by simpa using hHistory hs Z 0 0 hZero hShort)
    have he := congrArg (fun z : Trace (s:ℝ) E => z (rightEndpoint s.property.1)) hZ
    change restrictTrace s.property.2 (W₂-W₁) (rightEndpoint s.property.1) = 0 at he
    rw [restrictTrace_apply, ContinuousMap.sub_apply] at he
    exact (sub_eq_zero.mp he).symm

theorem forcedTrace_eq_zero_of_zero_prescribedData (U : Evolution T hT B) (s : Icc (0:ℝ) T)
    {C K : ℝ} (W : Trace T E)
    (hHistory : 0 < (s:ℝ) → ∀ (u g : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 u) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 u)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 B) u+g) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖u‖ ≤ C*‖b‖+K*‖traceToLp s.property.1 g‖)
    (hMean : 0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 W)) = 0)
    (hInit : (s:ℝ) = 0 → W s = 0)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W) (B t (W t)) (Icc 0 T) (t:ℝ)) :
    W = 0 := by
  apply U.forcedTrace_eq_of_prescribedData s 0 W 0 0 hHistory
  · simpa only [smul_zero] using hMean
  · intro _
    simp
  · exact hInit
  · intro _
    rfl
  · simpa only [ContinuousMap.zero_apply,add_zero] using hRate
  · intro t
    have hExt : traceExtension hT (0 : Trace T E) = fun _ => 0 := rfl
    simpa only [hExt,ContinuousMap.zero_apply,map_zero,add_zero] using
      (hasDerivWithinAt_const (t:ℝ) (Icc 0 T) (0:E))

end EulerLinearDuhamel.Evolution
