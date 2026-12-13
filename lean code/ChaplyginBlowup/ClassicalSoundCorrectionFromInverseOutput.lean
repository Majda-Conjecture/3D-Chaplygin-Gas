import ChaplyginBlowup.ClassicalSoundCorrectionFromWeakChaplyginPair
import ChaplyginBlowup.WeakChaplyginLocalIntegrability
import ChaplyginBlowup.ChapterThreePressureVelocityMemLp
import ChaplyginBlowup.WeightedInverseSoundTraceBridge

/-! The original Chapter 3 weak-pair and slab output satisfy the hypotheses
of the pointwise linearized solve on the same physical trace. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 14000000 in
theorem exists_classicalSoundCorrection_of_weightedInverseOutput_on_slab
    {T : ℝ} (hT : 0 < T) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (c f : SpaceTime → ℝ) (v Fext : SpaceTime → Space) (W : SlabEnergy T)
    (hcMeas : Measurable c) (hvMeas : Measurable v)
    {c₀ C₀ V₀ Kv : ℝ} (hcPos : 0 < c₀)
    (hcLo : ∀ z ∈ slabInterior T, c₀ ≤ c z) (hcHi : ∀ z ∈ slabInterior T, ‖c z‖ ≤ C₀)
    (hvHi : ∀ z ∈ slabInterior T, ‖v z‖ ≤ V₀)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ Kv)
    (hcA : ContDiffOn ℝ 2 c (slabInterior T))
    (hvA : ContDiffOn ℝ 2 v (slabInterior T))
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) Fext
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd))
    (U S S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => S l t))
    (hS₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => S₁ l t))
    (hSt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (S l)) (S₁ l t) (Icc 0 T) t)
    (c₁ : Icc (0:ℝ) T → Space → ℝ) (v₁ : Icc (0:ℝ) T → Space → Space)
    (hc₁ : ∀ t, ContDiff ℝ ∞ (c₁ t)) (hv₁ : ∀ t, ContDiff ℝ ∞ (v₁ t))
    (hc₁W : ∀ m, HasContinuousBoundedSpatialDerivativesTo m c₁)
    (hv₁W : ∀ m, HasContinuousBoundedSpatialDerivativesTo m v₁)
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x)) :
    let I := Icc (0:ℝ) T
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let c₀ (t : I) (x : Space) := c (t,x)
    let v₀ (t : I) (x : Space) := v (t,x)
    let Sphys (z : SpaceTime) := energyPairMap (χ z*f z,χ z • Fext z)
    (∀ t, ContDiff ℝ ∞ (c₀ t)) → (∀ t, ContDiff ℝ ∞ (v₀ t)) →
    (∀ m, HasContinuousBoundedSpatialDerivativesTo m c₀) →
    (∀ m, HasContinuousBoundedSpatialDerivativesTo m v₀) →
    (∀ l (t : I) x, HasDerivWithinAt
      (fun s => orderedDerivative l (c₀ (projIcc 0 T hT.le s)) x)
      (orderedDerivative l (c₁ t) x) I t) →
    (∀ l (t : I) x, HasDerivWithinAt
      (fun s => orderedDerivative l (v₀ (projIcc 0 T hT.le s)) x)
      (orderedDerivative l (v₁ t) x) I t) →
    AEStronglyMeasurable Sphys σ →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => Sphys (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ (t : I), Continuous (fun x : Space => Sphys (t,x))) →
    (∀ (t : I), (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => Sphys (t,x)) →
    ∃ (vCorr : SpaceTime → Space) (cCorr : SpaceTime → ℝ),
      ContDiff ℝ 2 vCorr ∧ ContDiff ℝ 2 cCorr ∧
      (∀ (t : I), ContDiff ℝ ∞ (fun x : Space => vCorr (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => cCorr (t,x))) ∧
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        χ (t,x) • energyPairMap (cCorr (t,x),vCorr (t,x))) ∧
      (∀ (t : I) x, soundLinearization v c vCorr cCorr (t,x) = (Fext (t,x),f (t,x))) ∧
      (acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0 → ∀ x, cCorr (0,x) = 0) := by
  intro I σ χ c₀' v₀ Sphys hc₀' hv₀ hcW hvW hCt hVt hSm hUraw hSrep hScont hS₀
  have hIn : ∀ᵐ z ∂slabVolume T, z ∈ slabInterior T :=
    ae_restrict_mem (slabInterior T).isOpen.measurableSet
  let p (z : SpaceTime) := (χ z)⁻¹*(W z).fst
  let w (z : SpaceTime) := (χ z)⁻¹ • (W z).snd
  have hLp : MemLp Sphys 2 σ := by
    have hQ := eq_jointEnergyTrace_of_slices hT.le hSm hSrep
    exact (memLp_congr_ae hQ.symm).mp (Lp.memLp (jointEnergyTrace hT.le (S [])))
  have hLp' : MemLp Sphys 2 (slabVolume T) := by rwa [slabVolume_eq_prod]
  have hfW : MemLp (fun z => χ z*f z) 2 (slabVolume T) :=
    (WithLp.fstL 2 ℝ ℝ Space).comp_memLp' hLp'
  have hFW : MemLp (fun z => χ z • Fext z) 2 (slabVolume T) :=
    (WithLp.sndL 2 ℝ ℝ Space).comp_memLp' hLp'
  obtain ⟨hp,hw,hp₃,hf,hF⟩ := weightedInverseWeakFields_memLp ha c f Fext W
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
  obtain ⟨hUm,hUrep⟩ := weightedInverseWeakFields_soundTrace (a := a) (R := R) hT.le c hcMeas W (U []) hUraw
  exact exists_classicalSoundCorrection_of_weakChaplyginPair hT a hR c p f v w Fext
    hPair (hcA.of_le (by norm_num)) (fun z hz => hcn z ⟨hz,mem_univ _⟩) hvA hpL hFlux hSource
    hvLp hjac hw hF hp₃ U S S₁ hU hS hS₁ hSt c₁ v₁ hc₁ hv₁ hc₁W hv₁W hc hv
    hc₀' hv₀ hcW hvW hCt hVt hUm hSm hUrep hSrep hScont hS₀

set_option maxHeartbeats 14000000 in
theorem exists_classicalSoundCorrection_of_weightedInverseOutput
    {T : ℝ} (hT : 0 < T) {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R)
    (c f : SpaceTime → ℝ) (v Fext : SpaceTime → Space) (W : SlabEnergy T)
    (hcMeas : Measurable c) (hvMeas : Measurable v)
    {c₀ C₀ V₀ Kv : ℝ} (hcPos : 0 < c₀)
    (hcLo : ∀ z : SpaceTime, c₀ ≤ c z) (hcHi : ∀ z : SpaceTime, ‖c z‖ ≤ C₀)
    (hvHi : ∀ z : SpaceTime, ‖v z‖ ≤ V₀)
    (hJac : ∀ z : SpaceTime, ‖velocityJacobian v z‖ ≤ Kv)
    (hcA : ContDiffOn ℝ 2 c (slabInterior T))
    (hvA : ContDiffOn ℝ 2 v (slabInterior T))
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) Fext
      (fun z => (conjugatingWeight a R z.2)⁻¹*(W z).fst)
      (fun z => (conjugatingWeight a R z.2)⁻¹ • (W z).snd))
    (U S S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => S l t))
    (hS₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => S₁ l t))
    (hSt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (S l)) (S₁ l t) (Icc 0 T) t)
    (c₁ : Icc (0:ℝ) T → Space → ℝ) (v₁ : Icc (0:ℝ) T → Space → Space)
    (hc₁ : ∀ t, ContDiff ℝ ∞ (c₁ t)) (hv₁ : ∀ t, ContDiff ℝ ∞ (v₁ t))
    (hc₁W : ∀ m, HasContinuousBoundedSpatialDerivativesTo m c₁)
    (hv₁W : ∀ m, HasContinuousBoundedSpatialDerivativesTo m v₁)
    (hc : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ c (t,x))
    (hv : ∀ (t : Icc (0:ℝ) T) x, DifferentiableAt ℝ v (t,x)) :
    let I := Icc (0:ℝ) T
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let c₀ (t : I) (x : Space) := c (t,x)
    let v₀ (t : I) (x : Space) := v (t,x)
    let Sphys (z : SpaceTime) := energyPairMap (χ z*f z,χ z • Fext z)
    (∀ t, ContDiff ℝ ∞ (c₀ t)) → (∀ t, ContDiff ℝ ∞ (v₀ t)) →
    (∀ m, HasContinuousBoundedSpatialDerivativesTo m c₀) →
    (∀ m, HasContinuousBoundedSpatialDerivativesTo m v₀) →
    (∀ l (t : I) x, HasDerivWithinAt
      (fun s => orderedDerivative l (c₀ (projIcc 0 T hT.le s)) x)
      (orderedDerivative l (c₁ t) x) I t) →
    (∀ l (t : I) x, HasDerivWithinAt
      (fun s => orderedDerivative l (v₀ (projIcc 0 T hT.le s)) x)
      (orderedDerivative l (v₁ t) x) I t) →
    AEStronglyMeasurable Sphys σ →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => Sphys (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ (t : I), Continuous (fun x : Space => Sphys (t,x))) →
    (∀ (t : I), (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => Sphys (t,x)) →
    ∃ (vCorr : SpaceTime → Space) (cCorr : SpaceTime → ℝ),
      ContDiff ℝ 2 vCorr ∧ ContDiff ℝ 2 cCorr ∧
      (∀ (t : I), ContDiff ℝ ∞ (fun x : Space => vCorr (t,x)) ∧
        ContDiff ℝ ∞ (fun x : Space => cCorr (t,x))) ∧
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        χ (t,x) • energyPairMap (cCorr (t,x),vCorr (t,x))) ∧
      (∀ (t : I) x, soundLinearization v c vCorr cCorr (t,x) = (Fext (t,x),f (t,x))) ∧
      (acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0 → ∀ x, cCorr (0,x) = 0) :=
  exists_classicalSoundCorrection_of_weightedInverseOutput_on_slab (a := a) (R := R) hT ha hR c f v Fext W
    hcMeas hvMeas hcPos (fun z _ => hcLo z) (fun z _ => hcHi z) (fun z _ => hvHi z)
    (Eventually.of_forall hJac) hcA hvA hPair U S S₁ hU hS hS₁ hSt c₁ v₁ hc₁ hv₁ hc₁W hv₁W hc hv

end ChaplyginBlowup.Acoustic
