import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.AcousticPhysicalCutoffTraces
import ChaplyginBlowup.AcousticCutoffGradientTrace

/-! The almost-everywhere weak cutoff representatives determine the
actual continuous cutoff traces, including both time endpoints. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 2200000 in
/-- If the weak cut fields agree with closed traces on almost every
spatial slice, continuity identifies the same traces on the whole slab. -/
theorem cutoff_kineticTrace_eq_at_all_times {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {U : Variables ℝ} (P : Trace T ScalarL2) (Ψ : Trace T Potential) (Q : Trace T SpatialL2)
    (Pχ : Trace T ScalarL2) (Qχ : Trace T SpatialL2)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => U.p (t,x)) =ᵐ[volume] (traceExtension hT.le P t : ScalarL2))
    (hΨ : ∀ᵐ t ∂timeMeasure T, (fun x => U.potential (t,x)) =ᵐ[volume] (traceExtension hT.le Ψ t : Potential))
    (hQ : ∀ᵐ t ∂timeMeasure T, (fun x => U.q (t,x)) =ᵐ[volume] (traceExtension hT.le Q t : SpatialL2))
    (hPχ : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).p (t,x)) =ᵐ[volume] traceToLp hT.le Pχ t)
    (hQχ : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).q (t,x)) =ᵐ[volume] traceToLp hT.le Qχ t) :
    let χ := outerCutoff R
    ∀ t : Icc (0:ℝ) T, ((Pχ t : Space → ℝ) =ᵐ[volume] fun x => χ x*P t x) ∧
      ((Qχ t : Space → Space) =ᵐ[volume] fun x => χ x • Q t x+Ψ t x • gradient χ x) := by
  intro χ
  have hχ := outerCutoff_smooth R
  have hK := outerCutoff_compact hR
  obtain ⟨S,_,hS,_,_⟩ := exists_closed_acousticCutoffTraces P Ψ hχ.continuous hK
  obtain ⟨V,hV⟩ := exists_acoustic_cutoffGradientTrace Ψ Q hχ hK
  have hST := cutoffTrace_ae hT.le P S hP hS
  have hVT : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).q (t,x)) =ᵐ[volume] traceToLp hT.le V t := by
    filter_upwards [hQ,hΨ,traceToLp_ae hT.le V] with t hQt hΨt hEq
    let s := projIcc 0 T hT.le t
    change traceToLp hT.le V t = V s at hEq
    rw [hEq]
    filter_upwards [hQt,hΨt,hV s] with x hQx hΨx hx
    change χ x • U.q (t,x)+U.potential (t,x) • gradient χ x = V s x
    rw [hQx,hΨx,hx]
    rfl
  have heP : Pχ = S := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [hPχ,hST] with t hPt hSt
    apply Lp.ext
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hPt) hSt
  have heQ : Qχ = V := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [hQχ,hVT] with t hQt hVt
    apply Lp.ext
    exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hQt) hVt
  rw [heP,heQ]
  exact fun t => ⟨hS t,hV t⟩

end ChaplyginBlowup.Acoustic
