import ChaplyginBlowup.WeightedNewtonNegativeResidualSource
import ChaplyginBlowup.ScaledSoundLinearCorrectionConstraint
import ChaplyginBlowup.SoundReflection

/-! The actual negative Newton residual lies in the reflection-invariant
forcing space. The same weighted linear solution then has the required
constraint on its closed scaled trace. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 8500000 in
theorem weightedDensitySource_reflection_of_neg_soundResidual {T a R : ℝ}
    (c f : SpaceTime → ℝ) (v F : SpaceTime → Space) (D : SlabEnergy T)
    (hc : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hv : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hcD : ∀ z ∈ slabInterior T, DifferentiableAt ℝ c z)
    (hvD : ∀ z ∈ slabInterior T, DifferentiableAt ℝ v z)
    (hSrc : ∀ z ∈ slabInterior T, (F z,f z) = -soundResidual v c z)
    (hD : (D : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap ((c z)⁻¹^2*(conjugatingWeight a R z.2*f z),conjugatingWeight a R z.2 • F z)) :
    soundSlabReflection T D = D := by
  let I := slabInterior T
  have hI : ∀ᵐ z : SpaceTime ∂((timeMeasure T).prod (volume : Measure Space)), z ∈ I :=
    Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T) |>.mono fun z hz => ⟨hz,mem_univ z.2⟩
  have hIR : MapsTo soundSpaceReflect I I := fun z hz => ⟨hz.1,mem_univ z.2⟩
  have hD' := (soundSlabReflection_measurePreserving T).quasiMeasurePreserving.ae hD
  apply Lp.ext
  filter_upwards [hI,hD,hD',soundSlabReflection_ae D] with z hz hD hD' hReflect
  let r := soundSpaceReflect
  have hRes := soundResidual_reflection_of_differentiable (O := (I : Set SpaceTime))
    (v := v) (c := c) (z := z) I.isOpen hIR hz hvD hcD
    (fun w hw => hv w.1 hw.1 w.2) (fun w hw => hc w.1 hw.1 w.2)
  have hPair := (hSrc (r z) (hIR hz)).trans (congrArg Neg.neg hRes)
  have hf : f (r z) = f z := by
    exact (congrArg Prod.snd hPair).trans (congrArg Prod.snd (hSrc z hz)).symm
  have hF : F (r z) = -F z := by
    have hLeft := congrArg Prod.fst hPair
    have hRight := congrArg Prod.fst (hSrc z hz)
    change F (r z) = -(-(soundResidual v c z).fst) at hLeft
    change F z = -(soundResidual v c z).fst at hRight
    rw [hLeft,hRight]
  have hχ : conjugatingWeight a R (r z).2 = conjugatingWeight a R z.2 := by
    simp only [r,soundSpaceReflect_apply,conjugatingWeight,norm_neg]
  change D (r z) = energyPairMap
    ((c (r z))⁻¹^2*(conjugatingWeight a R (r z).2*f (r z)),conjugatingWeight a R (r z).2 • F (r z)) at hD'
  change soundSlabReflection T D z = soundFibreReflection (D (r z)) at hReflect
  have hcR : c (r z) = c z := hc z.1 hz.1 z.2
  rw [hReflect,hD,hD',hχ,hf,hF,hcR,soundFibreReflection_apply]
  change energyPairMap (_, -(conjugatingWeight a R z.2 • -F z)) = _
  rw [smul_neg,neg_neg]
  rfl

set_option maxHeartbeats 7000000 in
theorem scaledSoundCorrectionConstraint_eq_zero_of_reflected_weightedInverse {T freq : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (m : ℕ) (c : SpaceTime → ℝ)
    (L : SlabEnergy T →L[ℝ] Trace T EnergySpace) (D : SlabEnergy T) (U : Trace T EnergySpace)
    (hc : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
    (hL : ∀ f, soundTraceReflection T (L f) = L (soundSlabReflection T f))
    (hD : soundSlabReflection T D = D)
    (hU : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le U (t,x) =
        energyPairMap (c (t,x)^2*(jointEnergyTrace hT.le (L D) (t,x)).fst,
          (jointEnergyTrace hT.le (L D) (t,x)).snd))
    (hInit : acousticScalarL2 (U (leftEndpoint hT.le)) = 0)
    (Z : ScaledSoundCorrectionSpace hT.le hf m)
    (hZ : ∀ t, scaledSlabSobolevValue (K := AcousticFibre) hT.le hf 2 m t Z = U t)
    (hZInit : scaledSlabSoundInitial hT.le hf m Z = acousticScalarL2 (U (leftEndpoint hT.le))) :
    scaledSoundCorrectionConstraint hT.le hf m Z = 0 := by
  have hTrace : soundTraceReflection T (L D) = L D := (hL D).trans (congrArg L hD)
  have hJoint : soundSlabReflection T (jointEnergyTrace hT.le (L D)) = jointEnergyTrace hT.le (L D) :=
    (jointEnergyTrace_soundTraceReflection hT.le (L D)).symm.trans (congrArg (jointEnergyTrace hT.le) hTrace)
  exact scaledSoundCorrectionConstraint_eq_zero_of_inverseReadout hT hf m c
    (jointEnergyTrace hT.le (L D)) U hc hJoint hU hInit Z hZ hZInit

end ChaplyginBlowup.Acoustic
