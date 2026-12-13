import ChaplyginBlowup.TimeTraceRestriction
import ChaplyginBlowup.TimeTraceBilinearApplication
import ChaplyginBlowup.TimeZeroEndpoint

/-! Localizing the same leading ray in label and angle preserves the
normalized equation and multiplies the original activation datum. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 15000000 in
theorem leadingCutoffTrace_same_prepared_history
    {T : ℝ} (s : Icc (0:ℝ) T) {O : Set D}
    (Q : D → Trace T (E →L[ℝ] F)) (A : D → Trace T (E →L[ℝ] E))
    (W : D → Trace T E) (u : D → ℝ → F) (a₀ : E) (χ : D → ℝ) (f : ℝ → ℝ)
    (hW : ContDiffOn ℝ ∞ W O) (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f)
    (hRead : ∀ y ∈ O, ∀ t : Icc (0:ℝ) T, Q y t (W y t) = u y t)
    (hMean : 0 < (s:ℝ) → ∀ y ∈ O,
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (W y))) = (s:ℝ) • a₀)
    (hInitial : (s:ℝ) = 0 → ∀ y ∈ O, W y s = a₀)
    (hRate : ∀ y ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt
      (traceExtension (s.property.1.trans s.property.2) (W y))
      (A y t (W y t)) (Icc 0 T) (t:ℝ)) :
    let S := O ×ˢ (univ : Set ℝ)
    let k (p : D × ℝ) := χ p.1*f p.2
    let U (p : D × ℝ) := k p • W p.1
    let a (p : D × ℝ) := k p • a₀
    let hT := s.property.1.trans s.property.2
    ContDiffOn ℝ ∞ U S ∧ ContDiffOn ℝ ∞ a S ∧
    (0 < (s:ℝ) → ∀ p ∈ S,
      totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2 (U p))) = (s:ℝ) • a p) ∧
    ((s:ℝ) = 0 → ∀ p ∈ S, U p s = a p) ∧
    (∀ p ∈ S, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (U p))
      (traceClmApply T (A p.1) (U p) t) (Icc 0 T) (t:ℝ)) ∧
    ∀ p ∈ S, ∀ t : Icc (0:ℝ) T, Q p.1 t (U p t) = k p • u p.1 t := by
  intro S k U a hT
  have hk : ContDiff ℝ ∞ k := (hχ.comp contDiff_fst).mul (hf.comp contDiff_snd)
  have hW' : ContDiffOn ℝ ∞ (fun p : D × ℝ => W p.1) S :=
    hW.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)
  refine ⟨hk.contDiffOn.smul hW',hk.contDiffOn.smul contDiffOn_const,?_,?_,?_,?_⟩
  · intro hs p hp
    change totalTimeIntegral s.property.1 (traceToLp s.property.1 (restrictTrace s.property.2
      (k p • W p.1))) = (s:ℝ) • (k p • a₀)
    rw [map_smul,map_smul,map_smul,hMean hs p.1 hp.1,smul_comm (k p) (s:ℝ) a₀]
  · intro hs p hp
    change (k p • W p.1) s = k p • a₀
    rw [ContinuousMap.smul_apply,hInitial hs p.1 hp.1]
  · intro p hp t
    have h := (hRate p.1 hp.1 t).const_smul (k p)
    change HasDerivWithinAt (fun r => k p • traceExtension hT (W p.1) r)
      (traceClmApply T (A p.1) (U p) t) (Icc 0 T) (t:ℝ)
    change HasDerivWithinAt (fun r => k p • traceExtension hT (W p.1) r)
      (A p.1 t ((k p • W p.1) t)) (Icc 0 T) (t:ℝ)
    change HasDerivWithinAt (fun r => k p • traceExtension hT (W p.1) r)
      (k p • A p.1 t (W p.1 t)) (Icc 0 T) (t:ℝ) at h
    rw [ContinuousMap.smul_apply,map_smul]
    exact h
  · intro p hp t
    change Q p.1 t ((k p • W p.1) t) = k p • u p.1 t
    rw [ContinuousMap.smul_apply,map_smul,hRead p.1 hp.1 t]

end ChaplyginBlowup.Ray
