import ChaplyginBlowup.ClassicalNewtonCorrectionFromPhysicalInverse
import ChaplyginBlowup.ScaledSoundNewtonStepFromClassicalTrace
import ChaplyginBlowup.ManuscriptNewtonSourceReflection

/-! The scaled increment and its high-order estimates belong to the
same reflected Chapter 3 correction that satisfies the Newton equation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 23000000 in
theorem exists_scaledSoundNewtonStep_of_weakInverseLifts
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a)
    (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b)
    (u : ScaledSoundCorrectionSpace hT.le hf b)
    (c c' f : SpaceTime → ℝ) (v F : SpaceTime → Space)
    (hExt : EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hvOdd : ∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hvS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hcS : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    {d D V K : ℝ} (hd : 0 < d)
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ D ∧ ‖v (t,x)‖ ≤ V)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ K)
    (hSource : ∀ (t : Icc (0:ℝ) T) x, (F (t,x),f (t,x)) = -soundResidual v c (t,x))
    (hfc : Continuous f) (hFC : Continuous F)
    (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (src : SlabEnergy T)
    (hL : ∀ q, soundTraceReflection T (L q) = L (soundSlabReflection T q))
    (U S S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t))
    (hS₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t))
    (hSt : ∀ w (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S w))
      (S₁ w t) (Icc 0 T) t)
    (hInit : acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0) :
    let χ := conjugatingWeight a R
    let P (z : SpaceTime) := energyPairMap (χ z.2*f z,χ z.2 • F z)
    let W := jointEnergyTrace hT.le (L src)
    (src : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      (fun z => energyPairMap ((c' z)⁻¹^2*(χ z.2*f z),χ z.2 • F z)) →
    IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
      (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => P (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ t : Icc (0:ℝ) T, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => P (t,x)) →
    (∀ t : Icc (0:ℝ) T, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b u t : Space → AcousticFibre)
      =ᵐ[volume] fun x => χ x • soundPerturbation v c (t,x)) →
    ∀ (bound : ℕ → ℝ),
    (∀ m, ∃ Wm : ScaledSoundCorrectionSpace hT.le hf (b+m),
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) Wm = U [] ∧ ‖Wm‖ ≤ bound m) →
    let A := weightedSoundRestLinear hT.le hf b a hR
    let B := weightedSoundBilinear hT.le hf ha hR b (by omega)
    ∃ (h : ScaledSoundCorrectionSpace hT.le hf b) (H : ∀ m, ScaledSoundCorrectionSpace hT.le hf (b+m)),
      angularFourierFactor • (A h+B u h+B h u) = -(angularFourierFactor • (A u+B u u)) ∧
      scaledSoundCorrectionConstraint hT.le hf b h = 0 ∧
      (∀ m, lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) (H m) = h) ∧
      (∀ m, scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) (H m) = U []) ∧
      ∀ m, ‖H m‖ ≤ bound m := by
  intro χ P W hSrc hPair hURep hSRep hS₀ hBase bound hLift A B
  have hRef : soundSlabReflection T src = src :=
    manuscriptNewtonForce_reflection_of_closed_trial c c' f v F src hc hv hcEven hvOdd hSource hExt hSrc
  have hCorrection := exists_classicalNewtonCorrection_of_physicalInverse hT ha hR c c' f v F W
    hExt hc hv Pc Pv hd hRange hJac hSource hfc hFC hPair U S S₁ hU hS hS₁ hSt hInit hURep hSRep hS₀
  let w := hCorrection.choose
  have hW := hCorrection.choose_spec
  let s := hW.choose
  have hData := hW.choose_spec
  have hwS (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => w (t,x)) := (hData.2.2.1 t).1
  have hsS (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x : Space => s (t,x)) := (hData.2.2.1 t).2
  have hEq (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (x : Space) :
      soundLinearization v c w s (t,x) = -soundResidual v c (t,x) :=
    hData.2.2.2.2.1 ⟨t,Ioo_subset_Icc_self ht⟩ x
  exact exists_scaledSoundNewtonStep_of_classicalInverseTrace hT hf ha hR b hb u c c' s v w hc
    hData.2.1 hv hData.1 hvS hwS hcS hsS hEq hExt hcEven L src (U [])
    hL hRef hInit hURep hData.2.2.2.1 hBase bound hLift

end ChaplyginBlowup.Acoustic
