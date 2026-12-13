import ChaplyginBlowup.ScaledSlabCoherentReadoutBounds
import ChaplyginBlowup.WeightedNewtonNegativeResidualReflection

/-! Read all orders of the same reflected inverse and put its base
correction in the closed reflection and initial-value subspace. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option synthInstance.maxHeartbeats 350000 in
set_option maxHeartbeats 7500000 in
theorem exists_constrainedScaledSoundReadouts_of_reflectedInverse
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (b : ℕ) (c c' : SpaceTime → ℝ)
    (hExt : EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (D : SlabEnergy T) (U : Trace T EnergySpace)
    (hL : ∀ f, soundTraceReflection T (L f) = L (soundSlabReflection T f))
    (hD : soundSlabReflection T D = D)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le U (t,x) =
        energyPairMap (c' (t,x)^2*(jointEnergyTrace hT.le (L D) (t,x)).fst,
          (jointEnergyTrace hT.le (L D) (t,x)).snd))
    (hInit : acousticScalarL2 (U (leftEndpoint hT.le)) = 0)
    (bound : ℕ → ℝ)
    (hLift : ∀ m, ∃ W : ScaledSoundCorrectionSpace hT.le hf (b+m),
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+m) W = U ∧ ‖W‖ ≤ bound m) :
    ∃ (w : ScaledSoundCorrectionSpace hT.le hf b)
      (W : ∀ m, ScaledSoundCorrectionSpace hT.le hf (b+m)),
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b w = U ∧
      scaledSoundCorrectionConstraint hT.le hf b w = 0 ∧
      (∀ m, lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m) (W m) = w) ∧
      ∀ m, ‖W m‖ ≤ bound m := by
  obtain ⟨w,W,hw,_,hLow,hBound⟩ :=
    exists_coherentScaledSlabReadouts_of_baseTrace (E := AcousticFibre) hT hf 2 b U bound hLift
  have hPhysical : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le U (t,x) =
        energyPairMap (c (t,x)^2*(jointEnergyTrace hT.le (L D) (t,x)).fst,
          (jointEnergyTrace hT.le (L D) (t,x)).snd) := by
    filter_upwards [hU,ae_timeInterior T] with t hUt ht
    filter_upwards [hUt] with x hx
    have hx' : c' (t,x) = c (t,x) := hExt ⟨Ioo_subset_Icc_self ht,mem_univ x⟩
    let z : AcousticFibre := jointEnergyTrace hT.le (L D) (t,x)
    exact hx.trans (congrArg (fun c₀ : ℝ => energyPairMap (c₀^2*z.fst,z.snd)) hx')
  have hwValue (t : Icc (0:ℝ) T) : scaledSlabSobolevValue (K := AcousticFibre) hT.le hf 2 b t w = U t := by
    exact (scaledSlabSobolevBaseTrace_apply (E := AcousticFibre) hT.le hf 2 b w t).symm.trans
      (congrArg (fun V : Trace T EnergySpace => V t) hw)
  have hwInitial : scaledSlabSoundInitial hT.le hf b w = acousticScalarL2 (U (leftEndpoint hT.le)) := by
    change acousticScalarL2 (scaledSlabSobolevValue (K := AcousticFibre) hT.le hf 2 b (leftEndpoint hT.le) w) = _
    exact congrArg acousticScalarL2 (hwValue (leftEndpoint hT.le))
  exact ⟨w,W,hw,scaledSoundCorrectionConstraint_eq_zero_of_reflected_weightedInverse
    hT hf b c L D U hc hL hD hPhysical hInit w hwValue hwInitial,hLow,hBound⟩

end ChaplyginBlowup.Acoustic
