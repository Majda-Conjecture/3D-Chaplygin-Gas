import ChaplyginBlowup.WeightedCoupledComponents

/-! The weighted inverse applied to the original scalar and vector forces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace InnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- Recover the supplied physical forcing from its weighted density encoding. -/
theorem weightedDensitySource_decode {T a R : ℝ} {c f : SpaceTime → ℝ} {F : SpaceTime → Space}
    (D : SlabEnergy T)
    (hc : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), c z ≠ 0)
    (hD : (D : SpaceTime → AcousticFibre) =ᵐ[(timeMeasure T).prod (volume : Measure Space)]
      fun z => energyPairMap ((c z)⁻¹^2*(conjugatingWeight a R z.2*f z),
        conjugatingWeight a R z.2 • F z)) :
    (fun z => (conjugatingWeight a R z.2)⁻¹ • (D z).snd) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] F ∧
    (fun z => (c z)^2*((conjugatingWeight a R z.2)⁻¹*(D z).fst)) =ᵐ[
      (timeMeasure T).prod (volume : Measure Space)] f := by
  constructor
  · filter_upwards [hD] with z hz
    have hχ := (conjugatingWeight_pos a R z.2).ne'
    rw [hz]
    change (conjugatingWeight a R z.2)⁻¹ • (conjugatingWeight a R z.2 • F z) = F z
    rw [smul_smul,inv_mul_cancel₀ hχ,one_smul]
  · filter_upwards [hD,hc] with z hz hcz
    have hχ := (conjugatingWeight_pos a R z.2).ne'
    rw [hz]
    change (c z)^2*((conjugatingWeight a R z.2)⁻¹*
      ((c z)⁻¹^2*(conjugatingWeight a R z.2*f z))) = f z
    field_simp [hcz,hχ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
/-- Apply the Neumann inverse to the original forces and keep the actual
ordinary Jacobi solution, acoustic state, and both equations for this drive. -/
theorem exists_weightedCoupledComponents_from_soundSource_with_weakPair_of_max_with_reflection {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ Kcap)
    (hSmall : I*((Kcap*|a|/2)*Real.sqrt T/R) ≤ 1/2) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let b (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫_ℝ
    let μ := slabMassMeasure T ρ
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let χ := conjugatingWeight a R
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x)) → AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    ∀ (P : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ H : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      P H t x = pullNormalised X ρ H (t,x)) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ M) →
    (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z‖ ≤ Kcurv) →
    ∀ (J : (q : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ 0 q)
      (F₀ Q : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
      (G : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I →
    (∀ D : SlabEnergy T, (F₀ D : SpaceTime → Space) =ᵐ[μ] fun z => (D z).snd) →
    (∀ D : SlabEnergy T,
      acousticScalarL2 (G D (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (G D)
      IsWeakChaplyginPair T c v (fun z => (D z).fst) (fun z => (D z).snd)
        (fun z => (U z).fst) (fun z => (U z).snd) ∧
      ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(D z).fst)
          (ordinaryJacobiPressureForcing v ρ 0 (F₀ D) (J (Q D)).velocity),
        (Q D : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ D z-velocitySkew v z (Y.state.q z)) ∧
        ((U : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ]
          (fun z => energyPairMap (Y.state.p z,(J (Q D)).velocity z+Y.state.q z))) →
    ∀ {Cρ : ℝ} {f : SpaceTime → ℝ} {F : SpaceTime → Space},
    Measurable c → (∀ᵐ z ∂σ, |(c z)⁻¹| ≤ Cρ) →
    MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • F z) 2 σ →
    ∃ (D : SlabEnergy T) (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace),
      let D' := D+E (L D)
      (D : SpaceTime → AcousticFibre) =ᵐ[σ] (fun z =>
        energyPairMap ((c z)⁻¹^2*(χ z.2*f z),χ z.2 • F z)) ∧
      ‖D'‖ ≤ 2*‖D‖ ∧ ‖L‖ ≤ 2*I ∧
      (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
        (_hvOdd : ∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x)),
        (∀ f, soundTraceReflection T (G f) = G (soundSlabReflection T f)) →
        ∀ f, soundTraceReflection T (L f) = L (soundSlabReflection T f)) ∧
      acousticScalarL2 (L D (leftEndpoint hT.le)) = 0 ∧
      let W := jointEnergyTrace hT.le (L D)
      let S := J (Q D')
      IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
        (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
      ∃ (Y : AcousticDriveSolution T hT c v (fun z => c z^2*(D' z).fst)
          (ordinaryJacobiPressureForcing v ρ 0 (F₀ D') S.velocity))
        (H : MassSlabL2 T ρ),
        (W : SpaceTime → AcousticFibre) =ᵐ[σ]
          (fun z => energyPairMap (Y.state.p z,S.velocity z+Y.state.q z)) ∧
        (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • F z+
          weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) ∧
        solvesJacobiLabel X v ρ b H 0 S.displacement ∧
        IsOrdinaryJacobiMomentum (T := T) v ρ b H S.velocity Y.source.q ∧
        IsMassSource (timeMeasure T) (fun t x => ρ (t,x))
          (fun z => weightedPressureBase a R v S.velocity F γ z+
            weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source ∧
        WeakBalanceOn (Ioo 0 T) Y.state.p
          (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
          (fun z => weightedScalarBase a R c f S.velocity z+
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) := by
  intro ρ γ b μ σ χ hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
    J F₀ Q G hGN hF₀ hOrd Cρ f F hcMeas hρCap hf hF
  obtain ⟨D,hD,_⟩ := exists_weightedDensitySource_of_soundSource (a := a) (R := R) hcMeas hρCap hf hF
  obtain ⟨E,L,hL,hReflection,hRead⟩ := exists_weightedCoupledComponents_of_contDiffTwo_of_max_with_reflection hT ha hR hK hI hd hM₀ hKcurv
    hv hc hV hDv hC hM hBd hSmall hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd J F₀ Q G hGN hF₀ hOrd
  let D' := D+E (L D)
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  have hIoo : ∀ᵐ z ∂σ, z.1 ∈ Ioo 0 T := by
    rw [← hσ]
    exact (ae_restrict_mem (measurableSet_Ioo.prod
      (MeasurableSet.univ : MeasurableSet (univ : Set Space)))).mono fun _ hz => hz.1
  have hcAE : ∀ᵐ z ∂σ, c z ≠ 0 := hIoo.mono fun z hz =>
    (inv_pos.mp (hd.trans_le (hLo z.1 hz z.2))).ne'
  obtain ⟨hForce,hScalar⟩ := weightedDensitySource_decode D hcAE hD
  obtain ⟨hD',hInitial,hPair,Y,H,hSame,hH,hLabel,hMomentum,hPressure,hBalance⟩ := hRead D
  have hFmass : (fun z => (χ z.2)⁻¹*(D z).fst) =ᵐ[σ] (fun z => (c z)⁻¹^2*f z) := by
    filter_upwards [hD] with z hz
    have hχ := (conjugatingWeight_pos a R z.2).ne'
    rw [hz]
    change (conjugatingWeight a R z.2)⁻¹*((c z)⁻¹^2*(conjugatingWeight a R z.2*f z)) = _
    field_simp [hχ]
  have hOriginal := hPair.congr_slab hFmass hForce EventuallyEq.rfl EventuallyEq.rfl
  refine ⟨D,E,L,hD,hD',hL,hReflection,hInitial,hOriginal,Y,H,hSame,?_,hLabel,hMomentum,?_,?_⟩
  · have hForce' : (fun z => (χ z.2)⁻¹ • (D z).snd) =ᵐ[μ] F := by
      apply (withDensity_absolutelyContinuous _ _).ae_le
      rw [hσ]
      exact hForce
    refine hH.trans (hForce'.mono fun z hz => ?_)
    change ((conjugatingWeight a R z.2)⁻¹ • (D z).snd) = F z at hz
    simp only [χ,D',hz]
  · apply hPressure.congr_raw
    filter_upwards [hForce] with z hz
    simp only [D',γ,ρ,weightedPressureBase,hz]
  · apply hBalance.congr_slab EventuallyEq.rfl EventuallyEq.rfl
    filter_upwards [hScalar] with z hz
    simp only [D',γ,ρ,weightedScalarBase,hz]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
/-- Apply the Neumann inverse to the original forces and keep the actual
ordinary Jacobi solution, acoustic state, and both equations for this drive. -/
theorem exists_weightedCoupledComponents_from_soundSource_with_weakPair_of_max {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ Kcap)
    (hSmall : I*((Kcap*|a|/2)*Real.sqrt T/R) ≤ 1/2) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let b (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫_ℝ
    let μ := slabMassMeasure T ρ
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let χ := conjugatingWeight a R
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x)) → AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    ∀ (P : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ H : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      P H t x = pullNormalised X ρ H (t,x)) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ M) →
    (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z‖ ≤ Kcurv) →
    ∀ (J : (q : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ 0 q)
      (F₀ Q : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
      (G : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I →
    (∀ D : SlabEnergy T, (F₀ D : SpaceTime → Space) =ᵐ[μ] fun z => (D z).snd) →
    (∀ D : SlabEnergy T,
      acousticScalarL2 (G D (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (G D)
      IsWeakChaplyginPair T c v (fun z => (D z).fst) (fun z => (D z).snd)
        (fun z => (U z).fst) (fun z => (U z).snd) ∧
      ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(D z).fst)
          (ordinaryJacobiPressureForcing v ρ 0 (F₀ D) (J (Q D)).velocity),
        (Q D : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ D z-velocitySkew v z (Y.state.q z)) ∧
        ((U : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ]
          (fun z => energyPairMap (Y.state.p z,(J (Q D)).velocity z+Y.state.q z))) →
    ∀ {Cρ : ℝ} {f : SpaceTime → ℝ} {F : SpaceTime → Space},
    Measurable c → (∀ᵐ z ∂σ, |(c z)⁻¹| ≤ Cρ) →
    MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • F z) 2 σ →
    ∃ (D : SlabEnergy T) (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace),
      let D' := D+E (L D)
      (D : SpaceTime → AcousticFibre) =ᵐ[σ] (fun z =>
        energyPairMap ((c z)⁻¹^2*(χ z.2*f z),χ z.2 • F z)) ∧
      ‖D'‖ ≤ 2*‖D‖ ∧ ‖L‖ ≤ 2*I ∧
      acousticScalarL2 (L D (leftEndpoint hT.le)) = 0 ∧
      let W := jointEnergyTrace hT.le (L D)
      let S := J (Q D')
      IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F
        (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) ∧
      ∃ (Y : AcousticDriveSolution T hT c v (fun z => c z^2*(D' z).fst)
          (ordinaryJacobiPressureForcing v ρ 0 (F₀ D') S.velocity))
        (H : MassSlabL2 T ρ),
        (W : SpaceTime → AcousticFibre) =ᵐ[σ]
          (fun z => energyPairMap (Y.state.p z,S.velocity z+Y.state.q z)) ∧
        (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • F z+
          weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) ∧
        solvesJacobiLabel X v ρ b H 0 S.displacement ∧
        IsOrdinaryJacobiMomentum (T := T) v ρ b H S.velocity Y.source.q ∧
        IsMassSource (timeMeasure T) (fun t x => ρ (t,x))
          (fun z => weightedPressureBase a R v S.velocity F γ z+
            weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source ∧
        WeakBalanceOn (Ioo 0 T) Y.state.p
          (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
          (fun z => weightedScalarBase a R c f S.velocity z+
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) := by
  intro ρ γ b μ σ χ hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
    J F₀ Q G hGN hF₀ hOrd Cρ f F hcMeas hρCap hf hF
  obtain ⟨D,E,L,hD,hD',hL,_,hInitial,hPair,Y,H,hSame,hH,hJacobi,hMom,hPressure,hScalar⟩ :=
    exists_weightedCoupledComponents_from_soundSource_with_weakPair_of_max_with_reflection hT ha hR hK hI hd hM₀ hKcurv
      hv hc hV hDv hC hM hBd hSmall hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
      J F₀ Q G hGN hF₀ hOrd hcMeas hρCap hf hF
  exact ⟨D,E,L,hD,hD',hL,hInitial,hPair,Y,H,hSame,hH,hJacobi,hMom,hPressure,hScalar⟩


theorem exists_weightedCoupledComponents_from_soundSource_with_weakPair {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ Kcap) :
    type_of% (exists_weightedCoupledComponents_from_soundSource_with_weakPair_of_max (X := X) hT ha hR hK hI hd hM₀ hKcurv hv hc hV hDv hC hM (physicalWeightBound_of_sum hBd)) :=
  exists_weightedCoupledComponents_from_soundSource_with_weakPair_of_max (X := X) hT ha hR hK hI hd hM₀ hKcurv hv hc hV hDv hC hM (physicalWeightBound_of_sum hBd)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
theorem exists_weightedCoupledComponents_from_soundSource {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ Kcap)
    (hSmall : I*((Kcap*|a|/2)*Real.sqrt T/R) ≤ 1/2) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ := relativeMassResidual ρ v
    let b (z : SpaceTime) := ⟪v z,conjugatingLogGradient a R z.2⟫_ℝ
    let μ := slabMassMeasure T ρ
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let χ := conjugatingWeight a R
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x)) → AEMeasurable ρ (slabVolume T) →
    (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => ρ (t,y)) x| ≤ 1/2) →
    MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) μ →
    AEMeasurable (lagrangianMass X ρ) (slabVolume T) →
    (∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) →
    ∀ (P : MassSlabL2 T ρ ≃ₗᵢ[ℝ] TimeL2 T SpatialL2),
    (∀ H : MassSlabL2 T ρ, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      P H t x = pullNormalised X ρ H (t,x)) →
    (∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ M) →
    (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z‖ ≤ Kcurv) →
    ∀ (J : (q : MassSlabL2 T ρ) → OrdinaryJacobiSolution X v ρ 0 q)
      (F₀ Q : SlabEnergy T →L[ℝ] MassSlabL2 T ρ)
      (G : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖G‖ ≤ I →
    (∀ D : SlabEnergy T, (F₀ D : SpaceTime → Space) =ᵐ[μ] fun z => (D z).snd) →
    (∀ D : SlabEnergy T,
      acousticScalarL2 (G D (leftEndpoint hT.le)) = 0 ∧
      let U := jointEnergyTrace hT.le (G D)
      IsWeakChaplyginPair T c v (fun z => (D z).fst) (fun z => (D z).snd)
        (fun z => (U z).fst) (fun z => (U z).snd) ∧
      ∃ Y : AcousticDriveSolution T hT c v (fun z => c z^2*(D z).fst)
          (ordinaryJacobiPressureForcing v ρ 0 (F₀ D) (J (Q D)).velocity),
        (Q D : SpaceTime → Space) =ᵐ[μ] (fun z => F₀ D z-velocitySkew v z (Y.state.q z)) ∧
        ((U : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ]
          (fun z => energyPairMap (Y.state.p z,(J (Q D)).velocity z+Y.state.q z))) →
    ∀ {Cρ : ℝ} {f : SpaceTime → ℝ} {F : SpaceTime → Space},
    Measurable c → (∀ᵐ z ∂σ, |(c z)⁻¹| ≤ Cρ) →
    MemLp (fun z => χ z.2*f z) 2 σ → MemLp (fun z => χ z.2 • F z) 2 σ →
    ∃ (D : SlabEnergy T) (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace),
      let D' := D+E (L D)
      (D : SpaceTime → AcousticFibre) =ᵐ[σ] (fun z =>
        energyPairMap ((c z)⁻¹^2*(χ z.2*f z),χ z.2 • F z)) ∧
      ‖D'‖ ≤ 2*‖D‖ ∧ ‖L‖ ≤ 2*I ∧
      acousticScalarL2 (L D (leftEndpoint hT.le)) = 0 ∧
      let W := jointEnergyTrace hT.le (L D)
      let S := J (Q D')
      ∃ (Y : AcousticDriveSolution T hT c v (fun z => c z^2*(D' z).fst)
          (ordinaryJacobiPressureForcing v ρ 0 (F₀ D') S.velocity))
        (H : MassSlabL2 T ρ),
        (W : SpaceTime → AcousticFibre) =ᵐ[σ]
          (fun z => energyPairMap (Y.state.p z,S.velocity z+Y.state.q z)) ∧
        (H : SpaceTime → Space) =ᵐ[μ] (fun z => χ z.2 • F z+
          weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) ∧
        solvesJacobiLabel X v ρ b H 0 S.displacement ∧
        IsOrdinaryJacobiMomentum (T := T) v ρ b H S.velocity Y.source.q ∧
        IsMassSource (timeMeasure T) (fun t x => ρ (t,x))
          (fun z => weightedPressureBase a R v S.velocity F γ z+
            weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source ∧
        WeakBalanceOn (Ioo 0 T) Y.state.p
          (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
          (fun z => weightedScalarBase a R c f S.velocity z+
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) := by
  intro ρ γ b μ σ χ hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
    J F₀ Q G hGN hF₀ hOrd Cρ f F mc hρCap hf hF
  obtain ⟨D,E,L,hD,hD',hL,hInitial,_,hTail⟩ :=
    exists_weightedCoupledComponents_from_soundSource_with_weakPair hT ha hR hK hI hd hM₀ hKcurv
      hv hc hV hDv hC hM hBd hSmall hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
      J F₀ Q G hGN hF₀ hOrd mc hρCap hf hF
  exact ⟨D,E,L,hD,hD',hL,hInitial,hTail⟩

end ChaplyginBlowup.Acoustic
