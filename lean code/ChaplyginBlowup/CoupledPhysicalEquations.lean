import ChaplyginBlowup.JacobiAcousticFixedPoint
import ChaplyginBlowup.CoupledWeakMass
import ChaplyginBlowup.JacobiRadialForcing
import ChaplyginBlowup.CoupledEnergyRepresentation
import ChaplyginBlowup.AcousticDriveLinearTrace
import ChaplyginBlowup.AcousticForceMassNorm

/-! A coupled force satisfying the actual fixed point gives the original
linearized equations on the physical slab with the same pressure. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 10000000 in
private theorem weakChaplyginPair_of_fixedForce_of_weakMomentum {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {c f : SpaceTime → ℝ} {a b : ℝ} (ha : 0 < a) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x) ∧ ρ (t,x) ≤ b) →
    Measurable c →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    (∀ (F : MassSlabL2 T ρ) (u : SpaceTime → Space)
      (S : AcousticDriveSolution T hT c v f (ordinaryJacobiPressureForcing v ρ 0 F u)),
      MemLp (F : SpaceTime → Space) 2 (slabVolume T) → MemLp u 2 (slabVolume T) →
      MemLp S.state.q 2 (slabVolume T) → MemLp S.state.p 2 (slabVolume T) →
      MemLp S.source.q 2 (slabVolume T) →
      IsOrdinaryJacobiMomentum (T := T) v ρ 0
        (fun z => F z-velocitySkew v z (S.state.q z)) u S.source.q →
      IsWeakLinearMomentum T c v F (fun z => u z+S.state.q z) S.state.p) →
    ∀ (F G : MassSlabL2 T ρ) (J : OrdinaryJacobiSolution X v ρ 0 G)
      (S : AcousticDriveSolution T hT c v f (ordinaryJacobiPressureForcing v ρ 0 F J.velocity)),
      (G : SpaceTime → Space) =ᵐ[μ] (fun z => F z-velocitySkew v z (S.state.q z)) →
      IsWeakChaplyginPair T c v (fun z => (c z^2)⁻¹*f z) F S.state.p
        (fun z => J.velocity z+S.state.q z) := by
  intro ρ μ hρ hc hSmall hMomentum F G J S hFixed
  have hρm : AEMeasurable ρ (slabVolume T) := hc.inv.aemeasurable
  have hLo (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : a ≤ ρ (t,x) :=
    (hρ t ht x).1
  have hMom := coupledMomentum_of_fixedForce hT ha hLo hρm hSmall F G J S hFixed
  have hWeak := weakMassBalance_add_solenoidal S.state _ S.mass_equation
    J.velocity_divergence (Lp.memLp _) hc
    (fun t ht x => ⟨ha.le.trans (hρ t ht x).1,(hρ t ht x).2⟩)
  have hMass : WeakBalanceOn (Ioo 0 T) S.state.p
      (fun z => vectorFlux (c z) (v z) (J.velocity z+S.state.q z) (S.state.p z))
      (fun z => (c z^2)⁻¹*f z+2*(spatialDivergence v z-materialDerivative v c z/c z)*S.state.p z) := by
    refine hWeak.congr_slab EventuallyEq.rfl EventuallyEq.rfl ?_
    filter_upwards [S.scalar_source] with z hz
    rw [hz]
  have hLe : ∀ᵐ z ∂slabVolume T, a ≤ ρ z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Space)))]
      with z hz
    exact hLo z.1 hz.1 z.2
  have hν := slabVolume_le_massMeasure ha hLe
  have hF : MemLp (F : SpaceTime → Space) 2 (slabVolume T) :=
    ((Lp.memLp F).smul_measure ENNReal.ofReal_ne_top).mono_measure hν
  have hu : MemLp (J.velocity : SpaceTime → Space) 2 (slabVolume T) :=
    ((Lp.memLp J.velocity).smul_measure ENNReal.ofReal_ne_top).mono_measure hν
  have hstate := S.state_l2
  have hsource := S.source_l2
  rw [← slabVolume_eq_prod] at hstate hsource
  let Q := WithLp.sndL 2 ℝ ℝ Space
  let P := WithLp.fstL 2 ℝ ℝ Space
  have hq : MemLp S.state.q 2 (slabVolume T) := Q.lipschitz.comp_memLp Q.map_zero hstate
  have hp : MemLp S.state.p 2 (slabVolume T) := P.lipschitz.comp_memLp P.map_zero hstate
  have hπ : MemLp S.source.q 2 (slabVolume T) := Q.lipschitz.comp_memLp Q.map_zero hsource
  exact ⟨hMass,hMomentum F J.velocity S hF hu hq hp hπ hMom⟩

theorem weakChaplyginPair_of_fixedForce {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {c f : SpaceTime → ℝ} {a b : ℝ} (ha : 0 < a) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x) ∧ ρ (t,x) ≤ b) →
    Measurable c →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    ContDiffOn ℝ ∞ c (slabInterior T) → ContDiffOn ℝ ∞ v (slabInterior T) →
    MemLp (fun z => (c z)^3) ⊤ (slabVolume T) → MemLp v ⊤ (slabVolume T) →
    MemLp (velocityJacobian v) ⊤ (slabVolume T) →
    ∀ (F G : MassSlabL2 T ρ) (J : OrdinaryJacobiSolution X v ρ 0 G)
      (S : AcousticDriveSolution T hT c v f (ordinaryJacobiPressureForcing v ρ 0 F J.velocity)),
      (G : SpaceTime → Space) =ᵐ[μ] (fun z => F z-velocitySkew v z (S.state.q z)) →
      IsWeakChaplyginPair T c v (fun z => (c z^2)⁻¹*f z) F S.state.p
        (fun z => J.velocity z+S.state.q z) := by
  intro ρ μ hρ hc hSmall hCs hVs hC hV hM
  apply weakChaplyginPair_of_fixedForce_of_weakMomentum hT ha hρ hc hSmall
  intro F u S hF hu hq hp hπ hMom
  have hPositive : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < c z :=
    fun z hz => inv_pos.mp (ha.trans_le (hρ z.1 hz.1 z.2).1)
  exact weakLinearMomentum_of_jacobi_acoustic hCs hc hPositive hVs S.state S.source
    S.state_sobolev S.source_sobolev hq hp hπ hF hu hC hV hM S.potential_equation hMom

/-- The same coupled fixed force supplies the weak physical equations for a
background with two joint derivatives. -/
theorem weakChaplyginPair_of_fixedForce_of_contDiffTwo {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {c f : SpaceTime → ℝ} {a b : ℝ} (ha : 0 < a) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, a ≤ ρ (t,x) ∧ ρ (t,x) ≤ b) →
    Measurable c →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    ContDiffOn ℝ 2 c (slabInterior T) → ContDiffOn ℝ 2 v (slabInterior T) →
    MemLp (fun z => (c z)^3) ⊤ (slabVolume T) → MemLp v ⊤ (slabVolume T) →
    MemLp (velocityJacobian v) ⊤ (slabVolume T) →
    MemLp (relativeMassResidual ρ v) ⊤ (slabVolume T) →
    ∀ (F G : MassSlabL2 T ρ) (J : OrdinaryJacobiSolution X v ρ 0 G)
      (S : AcousticDriveSolution T hT c v f (ordinaryJacobiPressureForcing v ρ 0 F J.velocity)),
      (G : SpaceTime → Space) =ᵐ[μ] (fun z => F z-velocitySkew v z (S.state.q z)) →
      IsWeakChaplyginPair T c v (fun z => (c z^2)⁻¹*f z) F S.state.p
        (fun z => J.velocity z+S.state.q z) := by
  intro ρ μ hρ hc hSmall hCs hVs hC hV hM hΓ
  apply weakChaplyginPair_of_fixedForce_of_weakMomentum hT ha hρ hc hSmall
  intro F u S hF hu hq hp hπ hMom
  have hPositive : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < c z :=
    fun z hz => inv_pos.mp (ha.trans_le (hρ z.1 hz.1 z.2).1)
  have hLe : ∀ᵐ z ∂slabVolume T, ρ z ≤ b := by
    filter_upwards [ae_restrict_mem (slabInterior T).isOpen.measurableSet] with z hz
    exact (hρ z.1 hz.1 z.2).2
  have hμ := slabMassMeasure_le_smul_volume hLe
  exact weakLinearMomentum_of_jacobi_acoustic_of_contDiffTwo hCs hc hPositive hVs S.state S.source
    S.state_sobolev S.source_sobolev hq hp hπ hF hu hC hV hM S.potential_equation hMom
    hμ ((hΓ.smul_measure ENNReal.ofReal_ne_top).mono_measure hμ)

end ChaplyginBlowup.Acoustic
