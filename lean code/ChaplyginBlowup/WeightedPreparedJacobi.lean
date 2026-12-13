import ChaplyginBlowup.WeightedChaplyginEnergy
import ChaplyginBlowup.JacobiDriftSource
import ChaplyginBlowup.JacobiAcousticPressure
import ChaplyginBlowup.JacobiRadialForcing
import ChaplyginBlowup.AcousticDriveSolution

/-!
At the weighted fixed point the same displacement has the weighted
Jacobi drift. The conversion also identifies the actual pressure source
in the sound equation without choosing a second acoustic solution.
-/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace ContDiff InnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 10300000 in
theorem OrdinaryJacobiSolution.with_conjugatingDrift {T : ℝ} {hT : 0 < T}
    (a R : ℝ) {X v : SpaceTime → Space} {c f : SpaceTime → ℝ} (F : SpaceTime → Space)
    {d : ℝ} (hd : 0 < d) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let b (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫_ℝ
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x)) → AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    ∀ {F₀ Q : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ 0 Q)
      (Y : AcousticDriveSolution T hT c v f (ordinaryJacobiPressureForcing v ρ 0 F₀ S.velocity)),
    (F₀ : SpaceTime → Space) =ᵐ[μ] (fun z =>
      conjugatingWeight a R z.2 • F z+
        (physicalWeightError a R c v z (energyPairMap (Y.state.p z,S.velocity z+Y.state.q z))).snd) →
    (Q : SpaceTime → Space) =ᵐ[μ] (fun z =>
      F₀ z-velocitySkew v z (Y.state.q z)) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    ∀ (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ H : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      L H t x = pullNormalised X ρ H (t,x)) →
    ∀ (K B J : SlabEndomorphism T),
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    ActsAsSlabCoefficient B (fun z => b (flowLift X z) • (1:Space →L[ℝ] Space)) →
    ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) →
    MemLp (velocityJacobian v) ∞ μ → MemLp (fun z => b z • (1:Space →L[ℝ] Space)) ∞ μ →
    ∃ G : MassSlabL2 T ρ,
      (G : SpaceTime → Space) =ᵐ[μ] (fun z =>
        conjugatingWeight a R z.2 • F z+weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) ∧
      solvesJacobiLabel X v ρ b G 0 S.displacement ∧
      IsOrdinaryJacobiMomentum (T := T) v ρ b G S.velocity Y.source.q ∧
      IsMassSource (timeMeasure T) (fun t x => ρ (t,x))
        (fun z => weightedPressureBase a R v S.velocity F γ z+
          weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source := by
  intro ρ γ b μ hLo hMeas hHalf F₀ Q S Y hF₀ hQ hPres hM hPos L hL K B J hK hB hJ hV hb
  let u := (S.velocity : SpaceTime → Space)
  let p := Y.state.p
  let q := Y.state.q
  let F' (z : SpaceTime) := conjugatingWeight a R z.2 • F z+
    (physicalWeightError a R c v z (energyPairMap (p z,u z+q z))).snd-
      velocitySkew v z (q z)
  have hQ' : (Q : SpaceTime → Space) =ᵐ[μ] F' := by
    filter_upwards [hF₀,hQ] with z h₀ hq
    change Q z = F₀ z-velocitySkew v z (q z) at hq
    change Q z = F' z
    rw [hq,h₀]
  have hLower : ∀ᵐ z ∂slabVolume T, d ≤ ρ z := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (MeasurableSet.univ : MeasurableSet (univ : Set Space)))] with z hz
    exact hLo z.1 hz.1 z.2
  have hAc : (timeMeasure T).prod (volume : Measure Space) ≪ μ := by
    rw [← slabVolume_eq_prod]
    exact Measure.absolutelyContinuous_of_le_smul (slabVolume_le_massMeasure hd hLower)
  have hSource : IsMassSource (timeMeasure T) (fun t x => ρ (t,x))
      (ordinaryJacobiPressureForcing v ρ 0 Q u) Y.source := by
    apply Y.vector_source.congr_raw
    filter_upwards [hAc.ae_le hQ] with z hz
    simp only [ordinaryJacobiPressureForcing,hz]
    abel
  have hπ := S.pressure_eq_massSource hMeas hd hLo hHalf Y.source Y.source_sobolev hSource
  obtain ⟨G,hG,hLabel,hWeak,_⟩ :=
    S.with_drift_source hPres hM hPos L hL K B J hK hB hJ hV hb
  refine ⟨G,?_,hLabel,?_,hSource.congr_raw ?_⟩
  · filter_upwards [hG,hQ'] with z hz hq
    change G z = Q z-b z • u z at hz
    change Q z = F' z at hq
    rw [hz,hq]
    exact conjugatedJacobi_drift_force a R c p v u q F z
  · intro φ
    refine (hWeak φ).trans (integral_congr_ae ?_)
    filter_upwards [hπ] with z hz
    rw [hz]
  · filter_upwards [hAc.ae_le hQ'] with z hz
    change Q z = F' z at hz
    calc
      _ = ordinaryJacobiPressureForcing v ρ 0 F' u z := by
        simp only [ordinaryJacobiPressureForcing,hz]
      _ = _ := conjugatedJacobi_pressureForcing a R c p v u q F z

set_option maxHeartbeats 14000000 in
/-- Read both weighted source equations from the same solution supplied
by the ordinary inverse at the Neumann fixed point. -/
theorem OrdinaryJacobiSolution.read_weightedFixedPoint_of_contDiffOne {T : ℝ} {hT : 0 < T}
    (a R : ℝ) {X v : SpaceTime → Space} {c f : SpaceTime → ℝ} (F : SpaceTime → Space)
    {d : ℝ} (hd : 0 < d) (hCs : ContDiffOn ℝ 1 c (slabInterior T)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let b (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫_ℝ
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x)) → AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    ∀ (U : Trace T EnergySpace) (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (D : SlabEnergy T) {F₀ Q : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ 0 Q)
      (Y : AcousticDriveSolution T hT c v (fun z => c z^2*((D+E U) z).fst)
        (ordinaryJacobiPressureForcing v ρ 0 F₀ S.velocity)),
    let χ := conjugatingWeight a R
    (D : SpaceTime → AcousticFibre) =ᵐ[σ]
      (fun z => energyPairMap ((c z)⁻¹^2*χ z.2*f z,χ z.2 • F z)) →
    ((E U : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ]
      (fun z => physicalWeightError a R c v z (jointEnergyTrace hT.le U z)) →
    ((jointEnergyTrace hT.le U : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ]
      (fun z => energyPairMap (Y.state.p z,S.velocity z+Y.state.q z)) →
    (F₀ : SpaceTime → Space) =ᵐ[μ] (fun z => ((D+E U) z).snd) →
    (Q : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ z-velocitySkew v z (Y.state.q z)) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    ∀ (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ H : MassSlabL2 T ρ, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      L H t x = pullNormalised X ρ H (t,x)) →
    ∀ (K B J : SlabEndomorphism T),
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    ActsAsSlabCoefficient B (fun z => b (flowLift X z) • (1:Space →L[ℝ] Space)) →
    ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) →
    MemLp (velocityJacobian v) ∞ μ → MemLp (fun z => b z • (1:Space →L[ℝ] Space)) ∞ μ →
    ∃ G : MassSlabL2 T ρ,
      (G : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • F z+
        weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) ∧
      solvesJacobiLabel X v ρ b G 0 S.displacement ∧
      IsOrdinaryJacobiMomentum (T := T) v ρ b G S.velocity Y.source.q ∧
      IsMassSource τ (fun t x => ρ (t,x))
        (fun z => weightedPressureBase a R v S.velocity F γ z+
          weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source ∧
      WeakBalanceOn (Ioo 0 T) Y.state.p
        (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
        (fun z => weightedScalarBase a R c f S.velocity z+
          weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) := by
  intro ρ γ b τ σ μ hLo hMeas hHalf U E D F₀ Q S Y χ hD hE hU hF₀ hQ hPres hM hPos
    L hL K B J hK hB hJ hV hb
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  have hμσ : μ ≪ σ := by
    rw [← hσ]
    exact withDensity_absolutelyContinuous _ _
  have hAdd : (fun z => (D+E U : SlabEnergy T) z) =ᵐ[σ]
      (fun z => energyPairMap ((c z)⁻¹^2*χ z.2*f z,χ z.2 • F z)+
        physicalWeightError a R c v z (energyPairMap (Y.state.p z,S.velocity z+Y.state.q z))) := by
    filter_upwards [Lp.coeFn_add D (E U),hD,hE,hU] with z h₀ h₁ h₂ h₃
    change (D+E U) z = D z+(E U) z at h₀
    rw [h₀,h₁,h₂,h₃]
  have hForce : (F₀ : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • F z+
      (physicalWeightError a R c v z (energyPairMap (Y.state.p z,S.velocity z+Y.state.q z))).snd) := by
    filter_upwards [hF₀,hμσ.ae_le hAdd] with z hz h₁
    rw [hz,h₁] <;> rfl
  obtain ⟨G,hG,hLabel,hWeak,hPressure⟩ :=
    OrdinaryJacobiSolution.with_conjugatingDrift a R F hd hLo hMeas hHalf S Y hForce hQ hPres hM hPos L hL K B J
      hK hB hJ hV hb
  refine ⟨G,hG,hLabel,hWeak,hPressure,Y.mass_equation.source_congr_ae measurableSet_Ioo ?_⟩
  have hProduct : (volume.restrict (Ioo 0 T)).prod (volume : Measure Space) = σ :=
    (Measure.restrict_prod_eq_prod_univ _).trans hσ
  rw [hProduct]
  have hIoo : ∀ᵐ z ∂σ, z ∈ Ioo 0 T ×ˢ (univ : Set Space) := by
    rw [← hσ]
    exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  filter_upwards [Y.scalar_source,hAdd,hIoo] with z h₀ hz hzi
  have hc : c z ≠ 0 := (inv_pos.mp (hd.trans_le (hLo z.1 hzi.1 z.2))).ne'
  have hC : DifferentiableAt ℝ c z :=
    (hCs.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hzi)).differentiableAt one_ne_zero
  have hγ : spatialDivergence v z-materialDerivative v c z/c z = γ z :=
    (relativeMassResidual_inv_sound hC hc).symm
  rw [h₀,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hc),one_mul,hz,hγ]
  exact conjugatedAcoustic_scalarForcing a R c Y.state.p γ f v S.velocity Y.state.q z

theorem OrdinaryJacobiSolution.read_weightedFixedPoint {T : ℝ} {hT : 0 < T}
    (a R : ℝ) {X v : SpaceTime → Space} {c f : SpaceTime → ℝ} (F : SpaceTime → Space)
    {d : ℝ} (hd : 0 < d) (hCs : ContDiffOn ℝ ∞ c (slabInterior T)) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let b (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫_ℝ
    let τ := timeMeasure T
    let σ := τ.prod (volume : Measure Space)
    let μ := slabMassMeasure T ρ
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x)) → AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    ∀ (U : Trace T EnergySpace) (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (D : SlabEnergy T) {F₀ Q : MassSlabL2 T ρ} (S : OrdinaryJacobiSolution X v ρ 0 Q)
      (Y : AcousticDriveSolution T hT c v (fun z => c z^2*((D+E U) z).fst)
        (ordinaryJacobiPressureForcing v ρ 0 F₀ S.velocity)),
    let χ := conjugatingWeight a R
    (D : SpaceTime → AcousticFibre) =ᵐ[σ]
      (fun z => energyPairMap ((c z)⁻¹^2*χ z.2*f z,χ z.2 • F z)) →
    ((E U : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ]
      (fun z => physicalWeightError a R c v z (jointEnergyTrace hT.le U z)) →
    ((jointEnergyTrace hT.le U : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ]
      (fun z => energyPairMap (Y.state.p z,S.velocity z+Y.state.q z)) →
    (F₀ : SpaceTime → Space) =ᵐ[μ] (fun z => ((D+E U) z).snd) →
    (Q : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ z-velocitySkew v z (Y.state.q z)) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    ∀ (L : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ H : MassSlabL2 T ρ, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      L H t x = pullNormalised X ρ H (t,x)) →
    ∀ (K B J : SlabEndomorphism T),
    ActsAsSlabCoefficient K (jacobiCurvature ρ v ∘ flowLift X) →
    ActsAsSlabCoefficient B (fun z => b (flowLift X z) • (1:Space →L[ℝ] Space)) →
    ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X) →
    MemLp (velocityJacobian v) ∞ μ → MemLp (fun z => b z • (1:Space →L[ℝ] Space)) ∞ μ →
    ∃ G : MassSlabL2 T ρ,
      (G : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • F z+
        weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) ∧
      solvesJacobiLabel X v ρ b G 0 S.displacement ∧
      IsOrdinaryJacobiMomentum (T := T) v ρ b G S.velocity Y.source.q ∧
      IsMassSource τ (fun t x => ρ (t,x))
        (fun z => weightedPressureBase a R v S.velocity F γ z+
          weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source ∧
      WeakBalanceOn (Ioo 0 T) Y.state.p
        (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
        (fun z => weightedScalarBase a R c f S.velocity z+
          weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) :=
  OrdinaryJacobiSolution.read_weightedFixedPoint_of_contDiffOne a R F hd (hCs.of_le (by simp))

end ChaplyginBlowup.Acoustic
