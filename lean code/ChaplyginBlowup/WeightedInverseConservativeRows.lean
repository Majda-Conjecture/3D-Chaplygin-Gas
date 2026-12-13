import ChaplyginBlowup.WeightedSoundPhysicalConservativeRows
import ChaplyginBlowup.WeakChaplyginLocalIntegrability
import ChaplyginBlowup.ChapterThreePressureVelocityMemLp
import ChaplyginBlowup.WeightedInverseSoundTraceBridge

/-! The pressure and velocity selected by the weighted Chapter 3 inverse
obey the four conservative equations used in the strong time estimates. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14000000 in
theorem weightedInverseOutput_weakFibreConservativeBalance_on_slab
    {T : ℝ} (hT : 0 ≤ T) {a R : ℝ} (ha : 0 ≤ a)
    (c f : SpaceTime → ℝ) (v F : SpaceTime → Space) (W : SlabEnergy T)
    (hcMeas : Measurable c) (hvMeas : Measurable v)
    {c₀ C₀ V₀ Kv : ℝ} (hcPos : 0 < c₀)
    (hcLo : ∀ z ∈ slabInterior T, c₀ ≤ c z) (hcHi : ∀ z ∈ slabInterior T, ‖c z‖ ≤ C₀)
    (hvHi : ∀ z ∈ slabInterior T, ‖v z‖ ≤ V₀)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ Kv)
    (hcA : ContDiffOn ℝ 2 c (slabInterior T)) (hvA : ContDiffOn ℝ 2 v (slabInterior T))
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd))
    (U S : Trace T EnergySpace) :
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let P (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT U (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    AEStronglyMeasurable P σ →
    (∀ᵐ t ∂τ, (fun x => P (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT S t : Space → AcousticFibre)) →
    let p (z : SpaceTime) := (χ z)⁻¹*(W z).fst
    let w (z : SpaceTime) := (χ z)⁻¹ • (W z).snd
    let V (z : SpaceTime) := energyPairMap (χ z*(c z^2*p z),χ z • w z)
    let Z (z : SpaceTime) := energyPairMap (c z,v z)
    let C (z : SpaceTime) := weightedSoundConservativeLower (conjugatingLogGradient a R z.2) (Z z)
      (fderiv ℝ (fun x => c (z.1,x)) z.2) (velocityJacobian v z)
    AEStronglyMeasurable V σ ∧
      (∀ᵐ t ∂τ, (fun x => V (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT U t : Space → AcousticFibre)) ∧
      ∀ i, WeakBalanceOn (Ioo 0 T) (fun z => soundFibreCoordinate i (V z))
        (fun z => weightedSoundConservativeFluxRow i (Z z) (V z))
        (fun z => soundFibreCoordinate i (P z+C z (V z))) := by
  intro τ σ χ P hU hSm hS p w V Z C
  have hIn : ∀ᵐ z ∂slabVolume T, z ∈ slabInterior T :=
    ae_restrict_mem (slabInterior T).isOpen.measurableSet
  have hLp : MemLp P 2 σ := by
    have hQ := eq_jointEnergyTrace_of_slices hT hSm hS
    exact (memLp_congr_ae hQ.symm).mp (Lp.memLp (jointEnergyTrace hT S))
  have hLp' : MemLp P 2 (slabVolume T) := by rwa [slabVolume_eq_prod]
  have hfW : MemLp (fun z => χ z*f z) 2 (slabVolume T) :=
    (WithLp.fstL 2 ℝ ℝ Space).comp_memLp' hLp'
  have hFW : MemLp (fun z => χ z • F z) 2 (slabVolume T) :=
    (WithLp.sndL 2 ℝ ℝ Space).comp_memLp' hLp'
  obtain ⟨hp,hw,hp₃,hf,hF⟩ := weightedInverseWeakFields_memLp ha c f F W
    hcMeas (hIn.mono hcHi) hfW hFW
  have hcn (z : SpaceTime) (hz : z ∈ slabInterior T) : c z ≠ 0 := (hcPos.trans_le (hcLo z hz)).ne'
  obtain ⟨hpL,hFlux,hSource⟩ := weakChaplyginPair_localIntegrability_of_memLp
    hcA hvA hcn hp hw hf
  have hvLp : MemLp v ⊤ (slabVolume T) :=
    memLp_top_of_bound hvMeas.aestronglyMeasurable V₀ (hIn.mono hvHi)
  have hOpen := (slabInterior T).isOpen
  have hσ : (volume : Measure SpaceTime).restrict (slabInterior T : Set SpaceTime) = slabVolume T := rfl
  have hJacMeas : AEStronglyMeasurable (velocityJacobian v) (slabVolume T) := by
    rw [← hσ]
    exact (velocityJacobian_contDiffOn_one_of_two hOpen hvA).continuousOn.aestronglyMeasurable hOpen.measurableSet
  have hjac : MemLp (velocityJacobian v) ⊤ (slabVolume T) :=
    memLp_top_of_bound hJacMeas Kv hJac
  obtain ⟨hUm,hUrep⟩ := weightedInverseWeakFields_soundTrace (a := a) (R := R) hT c hcMeas W U hU
  exact ⟨hUm,hUrep,hPair.weightedFibre_weakBalance (hcA.of_le (by norm_num))
    (fun z hz => hcn z ⟨hz,mem_univ _⟩)
    hvA hpL hFlux hSource hvLp hjac hw hF hp₃ (a := a) (R := R)⟩

set_option maxHeartbeats 14000000 in
theorem weightedInverseOutput_weakFibreConservativeBalance
    {T : ℝ} (hT : 0 ≤ T) {a R : ℝ} (ha : 0 ≤ a)
    (c f : SpaceTime → ℝ) (v F : SpaceTime → Space) (W : SlabEnergy T)
    (hcMeas : Measurable c) (hvMeas : Measurable v)
    {c₀ C₀ V₀ Kv : ℝ} (hcPos : 0 < c₀)
    (hcLo : ∀ z : SpaceTime, c₀ ≤ c z) (hcHi : ∀ z : SpaceTime, ‖c z‖ ≤ C₀)
    (hvHi : ∀ z : SpaceTime, ‖v z‖ ≤ V₀) (hJac : ∀ z : SpaceTime, ‖velocityJacobian v z‖ ≤ Kv)
    (hcA : ContDiffOn ℝ 2 c (slabInterior T)) (hvA : ContDiffOn ℝ 2 v (slabInterior T))
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd))
    (U S : Trace T EnergySpace) :
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let P (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT U (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    AEStronglyMeasurable P σ →
    (∀ᵐ t ∂τ, (fun x => P (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT S t : Space → AcousticFibre)) →
    let p (z : SpaceTime) := (χ z)⁻¹*(W z).fst
    let w (z : SpaceTime) := (χ z)⁻¹ • (W z).snd
    let V (z : SpaceTime) := energyPairMap (χ z*(c z^2*p z),χ z • w z)
    let Z (z : SpaceTime) := energyPairMap (c z,v z)
    let C (z : SpaceTime) := weightedSoundConservativeLower (conjugatingLogGradient a R z.2) (Z z)
      (fderiv ℝ (fun x => c (z.1,x)) z.2) (velocityJacobian v z)
    AEStronglyMeasurable V σ ∧
      (∀ᵐ t ∂τ, (fun x => V (t,x)) =ᵐ[volume]
        (traceExtension (E := EnergySpace) hT U t : Space → AcousticFibre)) ∧
      ∀ i, WeakBalanceOn (Ioo 0 T) (fun z => soundFibreCoordinate i (V z))
        (fun z => weightedSoundConservativeFluxRow i (Z z) (V z))
        (fun z => soundFibreCoordinate i (P z+C z (V z))) :=
  weightedInverseOutput_weakFibreConservativeBalance_on_slab (a := a) (R := R) hT ha c f v F W
    hcMeas hvMeas hcPos (fun z _ => hcLo z) (fun z _ => hcHi z) (fun z _ => hvHi z)
    (Eventually.of_forall hJac) hcA hvA hPair U S

end ChaplyginBlowup.Acoustic
