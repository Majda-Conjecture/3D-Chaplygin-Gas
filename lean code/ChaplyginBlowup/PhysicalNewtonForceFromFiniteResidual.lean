import ChaplyginBlowup.ScaledSoundPhysicalNewtonResidual
import ChaplyginBlowup.SoundNewtonResidualRegularity
import ChaplyginBlowup.WeightedNewtonNegativeResidualTimeSource

/-! The finite gauge of the actual trial residual supplies the physical
force and its strong time trace for the same Chapter 3 inverse. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 9000000 in
theorem exists_physicalNewtonForce_of_finiteResidual
    {T freq a R radius : ℝ} (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a)
    (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b)
    (u : ScaledSoundCorrectionSpace hT.le hf b) (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (hv : ContDiff ℝ 2 v) (hc : ContDiff ℝ 2 c)
    (hvS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hcS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hU : ∀ t : Icc (0:ℝ) T,
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u t : Space → AcousticFibre)
        =ᵐ[volume] fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) :
    let A := weightedSoundRestLinear hT.le hf b a hR
    let B := weightedSoundBilinear hT.le hf ha hR b (by omega)
    let N : Trace T EnergySpace := A u+B u u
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
  intro A B N Q hFinite
  have hN : ∀ t : Icc (0:ℝ) T, (N t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x •
        energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1) :=
    scaledSoundPhysicalNewtonResidual_ae hT hf ha hR b hb u v c hv hc hvS hcS hU
  have hCont : Continuous (soundResidual v c) :=
    continuousOn_univ.mp
      (soundResidual_contDiffOn_one_of_two isOpen_univ hv.contDiffOn hc.contDiffOn).continuousOn
  exact exists_negativeWeightedSoundPhysicalSource_of_finiteNewtonReadout
    (a := a) (R := R) (radius := radius) hT hf b N v c hN
    (fun t => hCont.comp (continuous_const.prodMk continuous_id)) hFinite

end ChaplyginBlowup.Acoustic
