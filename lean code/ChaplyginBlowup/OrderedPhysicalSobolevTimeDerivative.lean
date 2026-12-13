import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity
import ChaplyginBlowup.SoundConservativeSpatialTraceRate

/-! Strong derivatives of the same all-order Sobolev trace give classical
time derivatives of each spatial word at every point of the closed slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 15000000 in
theorem hasDerivWithinAt_orderedPhysicalSobolevWords
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {T : ℝ} (hT : 0 < T)
    (A B : List Space → Trace T (HilbertSpatialL2 K))
    (hA : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => A w t))
    (hB : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => B w t))
    (hAt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (A w))
      (B w t) (Icc 0 T) t)
    (a b : Icc (0:ℝ) T → Space → K)
    (ha : ∀ t, ContDiff ℝ ∞ (a t)) (hb : ∀ t, ContDiff ℝ ∞ (b t))
    (ha₀ : ∀ t, (A [] t : Space → K) =ᵐ[volume] a t)
    (hb₀ : ∀ t, (B [] t : Space → K) =ᵐ[volume] b t)
    (w : List Space) (t : Icc (0:ℝ) T) (x : Space) :
    HasDerivWithinAt (fun s => orderedDerivative w (a (projIcc 0 T hT.le s)) x)
      (orderedDerivative w (b t) x) (Icc 0 T) t := by
  obtain ⟨C,hC,hCs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives A hA
  obtain ⟨D,hD,hDs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives B hB
  have hPoint (U : List Space → Trace T (HilbertSpatialL2 K))
      (V : List Space → Trace T (Space →ᵇ K)) (u : Icc (0:ℝ) T → Space → K)
      (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
      (hu : ∀ t, ContDiff ℝ ∞ (u t)) (hu₀ : ∀ t, (U [] t : Space → K) =ᵐ[volume] u t)
      (hV : ∀ w t, (U w t : Space → K) =ᵐ[volume] (V w t : Space → K)) (s : Icc (0:ℝ) T) :
      (V w s : Space → K) = orderedDerivative w (u s) := by
    have hRep := (hU w.length s).ae_eq_orderedDerivative_of_smoothBase (hu s) (hu₀ s) w le_rfl
    exact Measure.eq_of_ae_eq ((hV w s).symm.trans hRep) (V w s).continuous
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w (hu s).contDiffOn)).continuous
  have hCa := hPoint A C a hA ha ha₀ hC
  have hDb := hPoint B D b hB hb hb₀ hD
  have hC' := hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (A w) (B w)
    (C w) (D w) (hAt w) (hC w) (hD w) t
  have h := (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hC'
  change HasDerivWithinAt (fun r => C w (projIcc 0 T hT.le r) x) (D w t x) (Icc 0 T) (t:ℝ) at h
  simpa only [hCa,hDb] using h

end ChaplyginBlowup.Acoustic
