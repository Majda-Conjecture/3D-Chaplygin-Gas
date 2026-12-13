import ChaplyginBlowup.TransverseHistoryPrescribedMeanSolve
import ChaplyginBlowup.TimeTraceRestrictionDeriv

/-! The actual prescribed-mean history determines the activation datum.
The zero-length history uses the original prescribed initial value. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 21000000 in
theorem exists_transverse_activationDatum_of_frameTraces
    {T C Kf L : ℝ} (s : Icc (0:ℝ) T) (hC : 0 ≤ C) (hKf : 0 < Kf) (hL : 0 ≤ L)
    (hGap : 0 < 1-C*((s:ℝ)/Real.pi)^2) {O : Set D} (hO : IsOpen O)
    (Q Q₁ : D → Trace T (E →L[ℝ] F)) (V H : D → Trace T (F →L[ℝ] F))
    (f : D → Trace T F) (a : D → E) (B : D → Trace T (E →L[ℝ] E)) (g : D → Trace T E)
    (hQ : ContDiffOn ℝ ∞ Q O) (hQ₁ : ContDiffOn ℝ ∞ Q₁ O)
    (hf : ContDiffOn ℝ ∞ f O) (ha : ContDiffOn ℝ ∞ a O)
    (hFrame : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → Q₁ x t = (V x t).comp (Q x t))
    (hD : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (Q x)) (Q₁ x t) (Icc 0 T) (t:ℝ))
    (hD₁ : ∀ x ∈ O, ∀ t ∈ Ioo 0 (s:ℝ),
      HasDerivAt (traceExtension (s.property.1.trans s.property.2) (Q₁ x))
        (-((traceExtension (s.property.1.trans s.property.2) (H x) t).comp
          (traceExtension (s.property.1.trans s.property.2) (Q x) t))) t)
    (hV : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ‖V x t‖ ≤ L)
    (hH : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ⟪H x t z,z⟫ ≤ C*‖z‖^2)
    (hFiber : ∀ x ∈ O, ∀ (t : Icc (0:ℝ) T), t ≤ s → ∀ z, ‖z‖ ≤ Kf*‖Q x t z‖)
    (hData : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T,
      let P := (Ring.inverse (gramOperator (Q x t))).comp (Q x t).adjoint
      B x t = -(2:ℝ) • P.comp (Q₁ x t) ∧ g x t = P (f x t)) :
    ∃ (i : D → E), ContDiffOn ℝ ∞ i O ∧
      ((s:ℝ) = 0 → i = a) ∧
      (0 < (s:ℝ) → ∃ hist : D → Trace (s:ℝ) E, ContDiffOn ℝ ∞ hist O ∧
        ∀ x ∈ O, i x = hist x (rightEndpoint s.property.1) ∧
          totalTimeIntegral s.property.1 (traceToLp s.property.1 (hist x)) = (s:ℝ) • a x ∧
          ∀ r : Icc (0:ℝ) (s:ℝ), HasDerivWithinAt (traceExtension s.property.1 (hist x))
            ((traceClmApply (s:ℝ) (restrictTrace s.property.2 (B x)) (hist x)+restrictTrace s.property.2 (g x)) r)
            (Icc 0 (s:ℝ)) (r:ℝ)) := by
  by_cases hs : 0 < (s:ℝ)
  · let lift (r : Icc (0:ℝ) (s:ℝ)) : Icc (0:ℝ) T := ⟨r,r.property.1,r.property.2.trans s.property.2⟩
    let Qs (x : D) := restrictTrace s.property.2 (Q x)
    let Qs₁ (x : D) := restrictTrace s.property.2 (Q₁ x)
    let Vs (x : D) := restrictTrace s.property.2 (V x)
    let Hs (x : D) := restrictTrace s.property.2 (H x)
    let fs (x : D) := restrictTrace s.property.2 (f x)
    let LQ : Trace T (E →L[ℝ] F) →L[ℝ] Trace (s:ℝ) (E →L[ℝ] F) := restrictTrace s.property.2
    let LF : Trace T F →L[ℝ] Trace (s:ℝ) F := restrictTrace s.property.2
    have hLQ := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := Trace T (E →L[ℝ] F)) (F := Trace (s:ℝ) (E →L[ℝ] F)) LQ
    have hLF := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Trace T F) (F := Trace (s:ℝ) F) LF
    have hQs : ContDiffOn ℝ ∞ Qs O := hLQ.comp_contDiffOn hQ
    have hQs₁ : ContDiffOn ℝ ∞ Qs₁ O := hLQ.comp_contDiffOn hQ₁
    have hfs : ContDiffOn ℝ ∞ fs O := hLF.comp_contDiffOn hf
    have hRate (x : D) (hx : x ∈ O) (r : Icc (0:ℝ) (s:ℝ)) :
        HasDerivWithinAt (traceExtension s.property.1 (Qs x)) (Qs₁ x r) (Icc 0 (s:ℝ)) (r:ℝ) :=
      hasDerivWithinAt_restrictTrace s.property.1 s.property.2 (Q x) r.property (hD x hx (lift r) r.property.2)
    have hCurv (x : D) (hx : x ∈ O) (r : ℝ) (hr : r ∈ Ioo 0 (s:ℝ)) :
        HasDerivAt (traceExtension s.property.1 (Qs₁ x))
          (-((traceExtension s.property.1 (Hs x) r).comp (traceExtension s.property.1 (Qs x) r))) r := by
      have hr₀ := Ioo_subset_Icc_self hr
      rw [traceExtension_restrictTrace_eqOn s.property.1 s.property.2 (H x) hr₀,
        traceExtension_restrictTrace_eqOn s.property.1 s.property.2 (Q x) hr₀]
      exact hasDerivAt_restrictTrace_interior s.property.1 s.property.2 (Q₁ x) hr (hD₁ x hx r hr)
    obtain ⟨hist,histSmooth,histRate⟩ := exists_transverseHistory_prescribedMean_of_frameTraces
      hs hC hKf hL hGap hO Qs Qs₁ Vs Hs fs a hQs hQs₁ hfs ha
      (fun x hx r => hFrame x hx (lift r) r.property.2) hRate hCurv
      (fun x hx r => hV x hx (lift r) r.property.2)
      (fun x hx r => hH x hx (lift r) r.property.2)
      (fun x hx r => hFiber x hx (lift r) r.property.2)
    let ev : Trace (s:ℝ) E →L[ℝ] E := ContinuousMap.evalCLM ℝ (rightEndpoint s.property.1)
    let i : D → E := ev ∘ hist
    refine ⟨i, ev.contDiff.comp_contDiffOn histSmooth, fun h => (hs.ne' h).elim,
      fun _ => ⟨hist,histSmooth,fun x hx => ⟨rfl,(histRate x hx).1,?_⟩⟩⟩
    intro r
    have h := (histRate x hx).2 r
    obtain ⟨hB,hg⟩ := hData x hx (lift r)
    simp only [ContinuousMap.add_apply, traceClmApply_apply, restrictTrace_apply]
    change HasDerivWithinAt (traceExtension s.property.1 (hist x))
      (B x (lift r) (hist x r)+g x (lift r)) (Icc 0 (s:ℝ)) (r:ℝ)
    rw [hB,hg]
    exact h
  · exact ⟨a,ha,fun _ => rfl,fun h => (hs h).elim⟩

end ChaplyginBlowup.Ray
