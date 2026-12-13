import ChaplyginBlowup.UnweightedSoundTimeLayers
import ChaplyginBlowup.SpatialWeakTranslationOperator

/-! Taking a fixed fibre component commutes with the actual strong
time layers and ordered spatial derivatives on the physical slab. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 7600000 in
theorem exists_soundTimeLayers_fibreMap {T : ℝ} (hT : 0 ≤ T) (q : ℕ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : AcousticFibre →L[ℝ] E)
    (U : Fin (q+1) → List Space → Trace T EnergySpace)
    (hU : ∀ i n t, HasSpatialWeakDerivativesTo n (fun w => U i w t))
    (hTime : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    ∃ V : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 E),
      (∀ i n t, HasSpatialWeakDerivativesTo n (fun w => V i w t)) ∧
      (∀ (i : Fin q) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT (V i.castSucc w)) (V i.succ w t) (Icc 0 T) t) ∧
      ∀ i w t, (V i w t : Space → E) =ᵐ[volume] fun x => L (U i w t x) := by
  let P : EnergySpace →L[ℝ] HilbertSpatialL2 E := L.compLpL (μ := volume) 2
  let V (i : Fin (q+1)) (w : List Space) : Trace T (HilbertSpatialL2 E) :=
    P.compLeftContinuous ℝ (Icc (0:ℝ) T) (U i w)
  refine ⟨V,?_,?_,fun i w t => L.coeFn_compLpL (U i w t)⟩
  · intro i n t w e hw
    exact (hU i n t w e hw).compLpL L
  · intro i w t
    exact P.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) (hTime i w t)

end ChaplyginBlowup.Acoustic
