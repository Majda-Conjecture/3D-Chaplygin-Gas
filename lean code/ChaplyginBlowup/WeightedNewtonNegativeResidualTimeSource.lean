import ChaplyginBlowup.ScaledSoundNegativeNewtonSource
import ChaplyginBlowup.WeightedNewtonSourcePhysicalRealization
import ChaplyginBlowup.WeightedNewtonNegativeResidualSource

/-! Realize the negative Newton residual as the one physical forcing
used in both the Chapter 3 spatial estimate and the time estimates. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 500000 in
set_option maxHeartbeats 9000000 in
theorem exists_negativeWeightedSoundPhysicalSource_of_finiteNewtonReadout
    {T freq a R radius : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ)
    (N : Trace T EnergySpace) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hN : ∀ t : Icc (0:ℝ) T, (N t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x •
        energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1))
    (hRes : ∀ t : Icc (0:ℝ) T, Continuous (fun x => soundResidual v c (t,x))) :
    let Q (m : ℕ) : ScaledSoundSourceSpace hT.le hf (b+m) →L[ℝ] Trace T EnergySpace :=
      scaledSoundSourceNewtonReadout hT.le hf (b+m)
    carlemanOrderNorm radius freq Q (angularFourierFactor • N) ≠ ⊤ →
    ∃ (S S₁ : List Space → Trace T EnergySpace) (f : SpaceTime → ℝ) (F : SpaceTime → Space),
      S [] = -N ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t)) ∧
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t)) ∧
      (∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w))
        (S₁ w t) (Icc 0 T) t) ∧
      Continuous f ∧ Continuous F ∧
      (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => f (t,x)) ∧ ContDiff ℝ ∞ (fun x => F (t,x))) ∧
      (∀ (t : Icc (0:ℝ) T) x, (F (t,x),f (t,x)) = -soundResidual v c (t,x)) ∧
      let χ (z : SpaceTime) := conjugatingWeight a R z.2
      let P (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)
      let D (w : List Space) := traceToLp hT.le (S w)
      (∀ t : Icc (0:ℝ) T, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) ∧
      (∀ m, HasTimeL2SpatialWeakDerivativesTo m D) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), D [] t x = P (t,x)) ∧
      AEStronglyMeasurable P ((timeMeasure T).prod (volume : Measure Space)) ∧
      (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) := by
  intro Q hFinite
  obtain ⟨S,S₁,hBase,hS,hS₁,hTime⟩ :=
    exists_negativeSoundSourceTimeLayers_of_finiteNewtonReadout (radius := radius) hT hf b N hFinite
  obtain ⟨f,F,hfC,hFC,hSmooth,hRep,hOrder,hProd,hMeas,hExt⟩ :=
    exists_weightedInversePhysicalSource_of_spatialTrace (a := a) (R := R) hT.le S hS
  have hNegative := physicalSource_eq_neg_soundResidual_of_trace a R N v c f F hN
    (by simpa only [hBase] using hRep)
    (fun t => hfC.comp (continuous_const.prodMk continuous_id))
    (fun t => hFC.comp (continuous_const.prodMk continuous_id)) hRes
  exact ⟨S,S₁,f,F,hBase,hS,hS₁,hTime,hfC,hFC,hSmooth,hNegative,hRep,hOrder,hProd,hMeas,hExt⟩

end ChaplyginBlowup.Acoustic
