import ChaplyginBlowup.LinearEvolutionPrescribedHistoryContinuation
import ChaplyginBlowup.LinearEvolutionActivationOperator
import ChaplyginBlowup.TimeMeanZeroPrimitive

/-! With a frozen reference generator, the actual label or angle difference
has the original forcing difference and the coefficient difference on the
same shifted solution. The normalization is any fixed scalar quotient. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 ≤ T}

set_option maxHeartbeats 5400000 in
omit [CompleteSpace E] in
theorem hasDerivWithinAt_frozenDifference
    (B₁ B₂ : Trace T (E →L[ℝ] E)) (f₁ f₂ W₁ W₂ : Trace T E) (c : ℝ)
    (h₁ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₁)
      (B₁ t (W₁ t)+f₁ t) (Icc 0 T) (t:ℝ))
    (h₂ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₂)
      (B₂ t (W₂ t)+f₂ t) (Icc 0 T) (t:ℝ)) :
    let W := c • (W₂-W₁)
    let F := c • (f₂-f₁+traceClmApply T (B₂-B₁) W₂)
    ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W)
      (B₁ t (W t)+F t) (Icc 0 T) (t:ℝ) := by
  intro W F t
  have hd := ((h₂ t).sub (h₁ t)).const_smul c
  apply hd.congr_deriv
  change c • ((B₂ t (W₂ t)+f₂ t)-(B₁ t (W₁ t)+f₁ t)) =
    B₁ t ((c • (W₂-W₁)) t)+(c • (f₂-f₁+traceClmApply T (B₂-B₁) W₂)) t
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    traceClmApply_apply, map_smul, map_sub, sub_apply, ← smul_add]
  congr 1
  abel

theorem totalTimeIntegral_restricted_frozenDifference {S : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (W₁ W₂ : Trace T E) (a₁ a₂ : E) (c : ℝ)
    (h₁ : totalTimeIntegral hS (traceToLp hS (restrictTrace hST W₁)) = S • a₁)
    (h₂ : totalTimeIntegral hS (traceToLp hS (restrictTrace hST W₂)) = S • a₂) :
    totalTimeIntegral hS (traceToLp hS (restrictTrace hST (c • (W₂-W₁)))) = S • (c • (a₂-a₁)) := by
  simp only [map_smul, map_sub, h₂,h₁,← smul_sub]
  rw [smul_comm c S]

set_option maxHeartbeats 5500000 in
theorem exists_anchoredForcingTraceMap {B : Trace T (E →L[ℝ] E)} (U : Evolution T hT B)
    (s : Icc (0:ℝ) T) : ∃ M : (E × Trace T E) →L[ℝ] Trace T E, ∀ (a : E) (f : Trace T E),
      M (a,f) s = a ∧ ∀ t : Icc (0:ℝ) T,
        HasDerivWithinAt (traceExtension hT (M (a,f))) (B t (M (a,f) t)+f t) (Icc 0 T) (t:ℝ) := by
  obtain ⟨M,hM,_⟩ := U.exists_activatedSolution_continuousLinear s
    (ContinuousLinearMap.snd ℝ E (Trace T E)) (ContinuousLinearMap.fst ℝ E (Trace T E))
  exact ⟨M,fun a f => ⟨(hM (a,f)).1,(hM (a,f)).2.1⟩⟩

set_option maxHeartbeats 5600000 in
theorem forcedTrace_frozenDifference_eq {B₁ B₂ : Trace T (E →L[ℝ] E)} (U : Evolution T hT B₁)
    (s : Icc (0:ℝ) T) (M : (E × Trace T E) →L[ℝ] Trace T E)
    (hM : ∀ (a : E) (f : Trace T E), M (a,f) s = a ∧ ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt (traceExtension hT (M (a,f))) (B₁ t (M (a,f) t)+f t) (Icc 0 T) (t:ℝ))
    (f₁ f₂ W₁ W₂ : Trace T E) (c : ℝ)
    (h₁ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₁)
      (B₁ t (W₁ t)+f₁ t) (Icc 0 T) (t:ℝ))
    (h₂ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W₂)
      (B₂ t (W₂ t)+f₂ t) (Icc 0 T) (t:ℝ)) :
    c • (W₂-W₁) = M (c • (W₂ s-W₁ s), c • (f₂-f₁+traceClmApply T (B₂-B₁) W₂)) := by
  let a := c • (W₂ s-W₁ s)
  let f := c • (f₂-f₁+traceClmApply T (B₂-B₁) W₂)
  have hVal : (c • (W₂-W₁)) s = M (a,f) s := (hM a f).1.symm
  exact U.forcedTrace_eq_of_value f _ _ s hVal (hasDerivWithinAt_frozenDifference B₁ B₂ f₁ f₂ W₁ W₂ c h₁ h₂)
    (hM a f).2

end EulerLinearDuhamel.Evolution
