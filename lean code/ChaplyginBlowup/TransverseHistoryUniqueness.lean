import ChaplyginBlowup.TransverseHistoryBoundAtActivation
import ChaplyginBlowup.LinearEvolutionHistoryAgreement

/-! A forced transverse trace is determined by the given history mean
and the same normalized equation on the full closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 18000000 in
theorem transverseTrace_eq_of_same_prescribedHistory {T C Kf L : ℝ} (hT : 0 < T) (s : Icc (0:ℝ) T)
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L) (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (V H : Trace T (F →L[ℝ] F))
    (B : Trace T (E →L[ℝ] E)) (U : Evolution T hT.le B) (g W₁ W₂ : Trace T E)
    (hFrame : ∀ t : Icc (0:ℝ) T, t ≤ s → Q₁ t = (V t).comp (Q t))
    (hD : ∀ t : Icc (0:ℝ) T, t ≤ s → HasDerivWithinAt (traceExtension hT.le Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension hT.le Q₁)
      (-((traceExtension hT.le H t).comp (traceExtension hT.le Q t))) t)
    (hV : ∀ t : Icc (0:ℝ) T, t ≤ s → ‖V t‖ ≤ L)
    (hH : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ⟪H t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ‖z‖ ≤ Kf*‖Q t z‖)
    (hB : ∀ t : Icc (0:ℝ) T, t ≤ s →
      B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t))
    (hDiffMean : 0 < (s:ℝ) → totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 W₁)) =
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 W₂)))
    (hZero : (s:ℝ) = 0 → W₁ s = W₂ s)
    (hW₁ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W₁)
      (B t (W₁ t)+g t) (Icc 0 T) (t:ℝ))
    (hW₂ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W₂)
      (B t (W₂ t)+g t) (Icc 0 T) (t:ℝ)) : W₁ = W₂ := by
  have hAct : W₁ s = W₂ s := by
    by_cases hs : 0 < (s:ℝ)
    · obtain ⟨_,_,hBound⟩ := transverseHistory_prescribedMean_bound_at_activation s hs hC hKf hL hGap
        (norm_nonneg Q) (norm_nonneg B) Q Q₁ V H B hFrame hD hD₁ hV hH hFiber le_rfl le_rfl hB
      let w₁ := restrictTrace s.property.2 W₁
      let w₂ := restrictTrace s.property.2 W₂
      let w := w₁-w₂
      have hMean : totalTimeIntegral s.property.1 (traceToLp s.property.1 w) = (s:ℝ) • (0:E) := by
        change totalTimeIntegral s.property.1 (traceToLp s.property.1 (w₁-w₂)) = _
        rw [map_sub,map_sub,smul_zero]
        exact sub_eq_zero.mpr (hDiffMean hs)
      have hRate (t : Icc (0:ℝ) (s:ℝ)) : HasDerivWithinAt (traceExtension s.property.1 w)
          ((traceClmApply (s:ℝ) (restrictTrace s.property.2 B) w+0) t) (Icc 0 (s:ℝ)) (t:ℝ) := by
        let t' : Icc (0:ℝ) T := ⟨t,t.property.1,t.property.2.trans s.property.2⟩
        have h₁ := hasDerivWithinAt_restrictTrace s.property.1 s.property.2 W₁ t.property (hW₁ t')
        have h₂ := hasDerivWithinAt_restrictTrace s.property.1 s.property.2 W₂ t.property (hW₂ t')
        have he := h₁.sub h₂
        change HasDerivWithinAt (traceExtension s.property.1 w)
          ((B t' (W₁ t')+g t')-(B t' (W₂ t')+g t')) (Icc 0 (s:ℝ)) (t:ℝ) at he
        apply he.congr_deriv
        change (B t' (W₁ t')+g t')-(B t' (W₂ t')+g t') = B t' (W₁ t'-W₂ t')+0
        rw [map_sub,add_zero,add_sub_add_right_eq_sub]
      have hNorm := hBound w 0 0 hMean hRate
      have hw : w = 0 := norm_eq_zero.mp (le_antisymm (by simpa only [map_zero,norm_zero,mul_zero,add_zero] using hNorm)
        (norm_nonneg w))
      have hAt := congrArg (fun v : Trace (s:ℝ) E => v ⟨s,s.property.1,le_rfl⟩) hw
      exact sub_eq_zero.mp hAt
    · exact hZero (le_antisymm (le_of_not_gt hs) s.property.1)
  have hLaw (W : Trace T E) (hW : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W)
        (B t (W t)+g t) (Icc 0 T) (t:ℝ)) : ∀ t ∈ Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT.le W)
        (B (projIcc 0 T hT.le t) (traceExtension hT.le W t)+traceExtension hT.le g t) (Icc 0 T) t := by
    intro t ht
    simpa only [traceExtension,projIcc_of_mem hT.le ht] using hW ⟨t,ht⟩
  have he := U.eqOn_of_forcedEquation_and_value Subset.rfl (convex_Icc (0:ℝ) T)
    (traceExtension hT.le W₁) (traceExtension hT.le W₂) (traceExtension hT.le g)
    (hLaw W₁ hW₁) (hLaw W₂ hW₂) s.property (by simpa only [traceExtension,projIcc_of_mem hT.le s.property] using hAct)
  apply ContinuousMap.ext
  intro t
  simpa only [traceExtension,projIcc_of_mem hT.le t.property] using he t.property

end ChaplyginBlowup.Ray
