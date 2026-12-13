import ChaplyginBlowup.TransverseHistoryUniformFrameBound
import ChaplyginBlowup.TimeTraceRestrictionDeriv

/-! The uniform frame estimate supplies the historical bound for the
physical generator on its actual initial interval. -/

noncomputable section

open Set
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem norm_restrictTrace_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S T : ℝ} (hST : S ≤ T) (f : Trace T H) : ‖restrictTrace hST f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun r => f.norm_coe_le_norm ⟨r,r.property.1,r.property.2.trans hST⟩

set_option maxHeartbeats 16500000 in
theorem transverseHistory_prescribedMean_bound_at_activation
    {T C Kf L Qmax Amax : ℝ} (s : Icc (0:ℝ) T) (hs : 0 < (s:ℝ))
    (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) (hQmax : 0 ≤ Qmax) (hAmax : 0 ≤ Amax)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (V H : Trace T (F →L[ℝ] F)) (A : Trace T (E →L[ℝ] E))
    (hFrame : ∀ t : Icc (0:ℝ) T, t ≤ s → Q₁ t = (V t).comp (Q t))
    (hD : ∀ t : Icc (0:ℝ) T, t ≤ s →
      HasDerivWithinAt (traceExtension (s.property.1.trans s.property.2) Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ t ∈ Ioo 0 (s:ℝ), HasDerivAt (traceExtension (s.property.1.trans s.property.2) Q₁)
      (-((traceExtension (s.property.1.trans s.property.2) H t).comp
        (traceExtension (s.property.1.trans s.property.2) Q t))) t)
    (hV : ∀ t : Icc (0:ℝ) T, t ≤ s → ‖V t‖ ≤ L)
    (hH : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ⟪H t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ‖z‖ ≤ Kf*‖Q t z‖)
    (hQBound : ‖Q‖ ≤ Qmax) (hABound : ‖A‖ ≤ Amax)
    (hA : ∀ t : Icc (0:ℝ) T, t ≤ s →
      A t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t)) :
    let κ := (1-C*((s:ℝ)/Real.pi)^2)/(Kf^2*(1+((s:ℝ)/Real.pi)*L)^2)
    let K := 2*Real.sqrt s*(1+Amax*(((s:ℝ)/Real.pi)*Qmax^2/κ))
    let D := 1+K*(Real.sqrt s*Amax)
    0 ≤ K ∧ 0 ≤ D ∧ ∀ (W g : Trace (s:ℝ) E) (b : E),
      totalTimeIntegral s.property.1 (traceToLp s.property.1 W) = (s:ℝ) • b →
      (∀ t : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 W)
        ((traceClmApply (s:ℝ) (restrictTrace s.property.2 A) W+g) t) (Icc 0 (s:ℝ)) (t:ℝ)) →
      ‖W‖ ≤ D*‖b‖+K*‖traceToLp s.property.1 g‖ := by
  let lift (r : Icc (0:ℝ) (s:ℝ)) : Icc (0:ℝ) T := ⟨r,r.property.1,r.property.2.trans s.property.2⟩
  have hCurv (r : ℝ) (hr : r ∈ Ioo 0 (s:ℝ)) :
      HasDerivAt (traceExtension s.property.1 (restrictTrace s.property.2 Q₁))
        (-((traceExtension s.property.1 (restrictTrace s.property.2 H) r).comp
          (traceExtension s.property.1 (restrictTrace s.property.2 Q) r))) r := by
    have hr₀ := Ioo_subset_Icc_self hr
    rw [traceExtension_restrictTrace_eqOn s.property.1 s.property.2 H hr₀,
      traceExtension_restrictTrace_eqOn s.property.1 s.property.2 Q hr₀]
    exact hasDerivAt_restrictTrace_interior s.property.1 s.property.2 Q₁ hr (hD₁ r hr)
  exact transverseHistory_prescribedMean_bound_of_frameTraces hs hC hKf hL hGap hQmax hAmax
    (restrictTrace s.property.2 Q) (restrictTrace s.property.2 Q₁) (restrictTrace s.property.2 V)
    (restrictTrace s.property.2 H) (restrictTrace s.property.2 A)
    (fun t => hFrame (lift t) t.property.2)
    (fun t => hasDerivWithinAt_restrictTrace s.property.1 s.property.2 Q t.property (hD (lift t) t.property.2))
    hCurv (fun t => hV (lift t) t.property.2) (fun t => hH (lift t) t.property.2)
    (fun t => hFiber (lift t) t.property.2) ((norm_restrictTrace_le _ Q).trans hQBound)
    ((norm_restrictTrace_le _ A).trans hABound) (fun t => hA (lift t) t.property.2)

end ChaplyginBlowup.Ray
