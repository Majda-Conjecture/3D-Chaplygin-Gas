import ChaplyginBlowup.WeightedCoupledPhysicalSource
import ChaplyginBlowup.WeightedInverseZeroOrderPolynomialReadout

/-! The actual weighted Neumann solution supplies the base case of the
spatial derivative induction with the original forces. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace InnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxRecDepth 4600 in
set_option maxHeartbeats 14000000 in
/-- The actual source, weak equations and polynomial zero-order bound are
read from one Neumann iterate and its one ordinary Jacobi solution. -/
theorem exists_weightedCoupledZeroOrderReadout_from_soundSource_with_weakPair_of_max_with_reflection (a₀ : ℕ) :
    ∃ d₀ : ℕ,
    ∀ {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ Kcap)
    (hSmall : I*((Kcap*|a|/2)*Real.sqrt T/R) ≤ 1/2),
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
    ∀ {Aparam α κ A Mρ Kγ : ℝ}, 2 ≤ Aparam → 0 ≤ α → 0 < κ → 0 ≤ A → 0 ≤ Mρ → 0 ≤ Kγ →
    (∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x))) →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x) ∧ ρ (t,x) ≤ A) →
    slabVolume T ≤ ENNReal.ofReal Mρ • μ →
    AEStronglyMeasurable γ (slabVolume T) → (∀ᵐ z ∂slabVolume T, |γ z| ≤ Kγ) →
    (∀ q, ‖(J q).kinematics.Dξ‖ ≤ (α/κ)*‖q‖ ∧
      ‖(J q).kinematics.ξ‖ ≤ α*‖(J q).kinematics.Dξ‖) →
    ∀ {cMin cMax : ℝ}, 0 < cMin → 0 ≤ cMax →
    (∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x) ∧ |c (t,x)| ≤ cMax) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (src : List Space → TimeL2 T EnergySpace),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (χ x*f (t,x),χ x • F (t,x))) →
    T⁻¹ ≤ Aparam^a₀ → d⁻¹ ≤ Aparam^a₀ → κ⁻¹ ≤ Aparam^a₀ →
    I ≤ Aparam^a₀ → Mρ ≤ Aparam^a₀ → Kγ ≤ Aparam^a₀ → A ≤ Aparam^a₀ →
    α ≤ Aparam^a₀ → cMax ≤ Aparam^a₀ → |Cρ| ≤ Aparam^a₀ → ‖Q‖ ≤ Aparam^a₀ →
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
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) ∧
        ∃ top : PhysicalInverseSpatialReadout S Y 0,
          top.sobolevSize 0 ≤ Aparam^d₀*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨d₀,hZero⟩ := exists_weightedInverseZeroOrderReadout_le_pow a₀
  refine ⟨d₀,?_⟩
  intro T a R Kcap I d M Kcurv hT ha hR hK hI hd hM₀ hKcurv X v c hv hc hV hDv hC hM hBd hSmall
    ρ γ b μ σ χ hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
    J F₀ Q G hGN hF₀ hOrd Cρ f F hcMeas hρCap hf hF
    Aparam α κ A Mρ Kγ hParam hα hκ hA hMρ hKγ hρSlices hRange hVol mγ hγ hKine
    cMin cMax hMin hMax hSound hcSlices hvSlices Bg hBg hBg₀ src hSrc
    hT₀ hd₀ hκ₀ hI₀ hM₀' hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  obtain ⟨D,E,L,hD,hD',hL,hReflection,hInitial,hPair,Y,H,hSame,hH,hJacobi,hMom,hPressure,hScalar⟩ :=
    exists_weightedCoupledComponents_from_soundSource_with_weakPair_of_max_with_reflection hT ha hR hK hI hd hM₀ hKcurv
      hv hc hV hDv hC hM hBd hSmall hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
      J F₀ Q G hGN hF₀ hOrd hcMeas hρCap hf hF
  let D' := D+E (L D)
  let S := J (Q D')
  obtain ⟨hRate,hDisp⟩ := hKine (Q D')
  obtain ⟨top,hTop⟩ := hZero hParam hT hd hA hMρ hKγ hα hκ D D' hD' L hL Q S Y hSame
    hρSlices hRange hVol mγ hγ hRate hDisp hMin hMax hSound hcSlices hvSlices Bg hBg hBg₀
    hcMeas hρCap src hD hSrc hT₀ hd₀ hκ₀ hI₀ hM₀' hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  exact ⟨D,E,L,hD,hD',hL,hReflection,hInitial,hPair,Y,H,hSame,hH,hJacobi,hMom,hPressure,hScalar,top,hTop⟩

set_option maxRecDepth 4600 in
set_option maxHeartbeats 14000000 in
/-- The actual source, weak equations and polynomial zero-order bound are
read from one Neumann iterate and its one ordinary Jacobi solution. -/
theorem exists_weightedCoupledZeroOrderReadout_from_soundSource_with_weakPair_of_max (a₀ : ℕ) :
    ∃ d₀ : ℕ,
    ∀ {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+max (|c z|^3) |(c z)⁻¹| ≤ Kcap)
    (hSmall : I*((Kcap*|a|/2)*Real.sqrt T/R) ≤ 1/2),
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
    ∀ {Aparam α κ A Mρ Kγ : ℝ}, 2 ≤ Aparam → 0 ≤ α → 0 < κ → 0 ≤ A → 0 ≤ Mρ → 0 ≤ Kγ →
    (∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x))) →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x) ∧ ρ (t,x) ≤ A) →
    slabVolume T ≤ ENNReal.ofReal Mρ • μ →
    AEStronglyMeasurable γ (slabVolume T) → (∀ᵐ z ∂slabVolume T, |γ z| ≤ Kγ) →
    (∀ q, ‖(J q).kinematics.Dξ‖ ≤ (α/κ)*‖q‖ ∧
      ‖(J q).kinematics.ξ‖ ≤ α*‖(J q).kinematics.Dξ‖) →
    ∀ {cMin cMax : ℝ}, 0 < cMin → 0 ≤ cMax →
    (∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x) ∧ |c (t,x)| ≤ cMax) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (src : List Space → TimeL2 T EnergySpace),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (χ x*f (t,x),χ x • F (t,x))) →
    T⁻¹ ≤ Aparam^a₀ → d⁻¹ ≤ Aparam^a₀ → κ⁻¹ ≤ Aparam^a₀ →
    I ≤ Aparam^a₀ → Mρ ≤ Aparam^a₀ → Kγ ≤ Aparam^a₀ → A ≤ Aparam^a₀ →
    α ≤ Aparam^a₀ → cMax ≤ Aparam^a₀ → |Cρ| ≤ Aparam^a₀ → ‖Q‖ ≤ Aparam^a₀ →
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
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) ∧
        ∃ top : PhysicalInverseSpatialReadout S Y 0,
          top.sobolevSize 0 ≤ Aparam^d₀*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨d₀,h⟩ := exists_weightedCoupledZeroOrderReadout_from_soundSource_with_weakPair_of_max_with_reflection a₀
  refine ⟨d₀,?_⟩
  intro T a R Kcap I d M Kcurv hT ha hR hK hI hd hM₀ hKcurv X v c hv hc hV hDv hC hM hBd hSmall
    ρ γ b μ σ χ hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
    J F₀ Q G hGN hF₀ hOrd Cρ f F hcMeas hρCap hf hF
    Aparam α κ A Mρ Kγ hParam hα hκ hA hMρ hKγ hρSlices hRange hVol mγ hγ hKine
    cMin cMax hMin hMax hSound hcSlices hvSlices Bg hBg hBg₀ src hSrc
    hT₀ hd₀ hκ₀ hI₀ hM₀' hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  obtain ⟨D,E,L,hD,hD',hL,_,hInitial,hPair,Y,H,hSame,hH,hJacobi,hMom,hPressure,hScalar,top,hTop⟩ :=
    h hT ha hR hK hI hd hM₀ hKcurv hv hc hV hDv hC hM hBd hSmall hLo hρ hHalf
      hPres hWm hWpos P hP hDvBd hCurvBd J F₀ Q G hGN hF₀ hOrd hcMeas hρCap hf hF
      hParam hα hκ hA hMρ hKγ hρSlices hRange hVol mγ hγ hKine hMin hMax hSound
      hcSlices hvSlices Bg hBg hBg₀ src hSrc hT₀ hd₀ hκ₀ hI₀ hM₀' hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  exact ⟨D,E,L,hD,hD',hL,hInitial,hPair,Y,H,hSame,hH,hJacobi,hMom,hPressure,hScalar,top,hTop⟩


set_option maxRecDepth 4600 in
set_option maxHeartbeats 14000000 in
theorem exists_weightedCoupledZeroOrderReadout_from_soundSource_with_weakPair (a₀ : ℕ) :
    ∃ d₀ : ℕ,
    ∀ {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ Kcap)
    (hSmall : I*((Kcap*|a|/2)*Real.sqrt T/R) ≤ 1/2),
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
    ∀ {Aparam α κ A Mρ Kγ : ℝ}, 2 ≤ Aparam → 0 ≤ α → 0 < κ → 0 ≤ A → 0 ≤ Mρ → 0 ≤ Kγ →
    (∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x))) →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x) ∧ ρ (t,x) ≤ A) →
    slabVolume T ≤ ENNReal.ofReal Mρ • μ →
    AEStronglyMeasurable γ (slabVolume T) → (∀ᵐ z ∂slabVolume T, |γ z| ≤ Kγ) →
    (∀ q, ‖(J q).kinematics.Dξ‖ ≤ (α/κ)*‖q‖ ∧
      ‖(J q).kinematics.ξ‖ ≤ α*‖(J q).kinematics.Dξ‖) →
    ∀ {cMin cMax : ℝ}, 0 < cMin → 0 ≤ cMax →
    (∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x) ∧ |c (t,x)| ≤ cMax) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (src : List Space → TimeL2 T EnergySpace),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (χ x*f (t,x),χ x • F (t,x))) →
    T⁻¹ ≤ Aparam^a₀ → d⁻¹ ≤ Aparam^a₀ → κ⁻¹ ≤ Aparam^a₀ →
    I ≤ Aparam^a₀ → Mρ ≤ Aparam^a₀ → Kγ ≤ Aparam^a₀ → A ≤ Aparam^a₀ →
    α ≤ Aparam^a₀ → cMax ≤ Aparam^a₀ → |Cρ| ≤ Aparam^a₀ → ‖Q‖ ≤ Aparam^a₀ →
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
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) ∧
        ∃ top : PhysicalInverseSpatialReadout S Y 0,
          top.sobolevSize 0 ≤ Aparam^d₀*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨d₀,h⟩ := exists_weightedCoupledZeroOrderReadout_from_soundSource_with_weakPair_of_max a₀
  refine ⟨d₀,?_⟩
  intro T a R Kcap I d M Kcurv hT ha hR hK hI hd hM₀ hKcurv X v c hv hc hV hDv hC hM hBd
  exact h (X := X) hT ha hR hK hI hd hM₀ hKcurv hv hc hV hDv hC hM (physicalWeightBound_of_sum hBd)

set_option maxRecDepth 4600 in
set_option maxHeartbeats 14000000 in
theorem exists_weightedCoupledZeroOrderReadout_from_soundSource (a₀ : ℕ) :
    ∃ d₀ : ℕ,
    ∀ {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ Kcap)
    (hSmall : I*((Kcap*|a|/2)*Real.sqrt T/R) ≤ 1/2),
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
    ∀ {Aparam α κ A Mρ Kγ : ℝ}, 2 ≤ Aparam → 0 ≤ α → 0 < κ → 0 ≤ A → 0 ≤ Mρ → 0 ≤ Kγ →
    (∀ t ∈ Ioo 0 T, Continuous (fun x : Space => ρ (t,x))) →
    (∀ t ∈ Ioo 0 T, ∀ x, d ≤ ρ (t,x) ∧ ρ (t,x) ≤ A) →
    slabVolume T ≤ ENNReal.ofReal Mρ • μ →
    AEStronglyMeasurable γ (slabVolume T) → (∀ᵐ z ∂slabVolume T, |γ z| ≤ Kγ) →
    (∀ q, ‖(J q).kinematics.Dξ‖ ≤ (α/κ)*‖q‖ ∧
      ‖(J q).kinematics.ξ‖ ≤ α*‖(J q).kinematics.Dξ‖) →
    ∀ {cMin cMax : ℝ}, 0 < cMin → 0 ≤ cMax →
    (∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x) ∧ |c (t,x)| ≤ cMax) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    ∀ (src : List Space → TimeL2 T EnergySpace),
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), src [] t x =
      energyPairMap (χ x*f (t,x),χ x • F (t,x))) →
    T⁻¹ ≤ Aparam^a₀ → d⁻¹ ≤ Aparam^a₀ → κ⁻¹ ≤ Aparam^a₀ →
    I ≤ Aparam^a₀ → Mρ ≤ Aparam^a₀ → Kγ ≤ Aparam^a₀ → A ≤ Aparam^a₀ →
    α ≤ Aparam^a₀ → cMax ≤ Aparam^a₀ → |Cρ| ≤ Aparam^a₀ → ‖Q‖ ≤ Aparam^a₀ →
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
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) ∧
        ∃ top : PhysicalInverseSpatialReadout S Y 0,
          top.sobolevSize 0 ≤ Aparam^d₀*weightedInverseSourceSobolevNorm src 0 := by
  obtain ⟨d₀,hCore⟩ := exists_weightedCoupledZeroOrderReadout_from_soundSource_with_weakPair a₀
  refine ⟨d₀,?_⟩
  intro T a R Kcap I d M Kcurv hT ha hR hK hI hd hM₀ hKcurv X v c hv hc hV hDv hC hM hBd hSmall
    ρ γ b μ σ χ hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
    J F₀ Q G hGN hF₀ hOrd Cρ f F hcMeas hρCap hf hF
    Aparam α κ A Mρ Kγ hParam hα hκ hA hMρ hKγ hρSlices hRange hVol mγ hγ hKine
    cMin cMax hMin hMax hSound hcSlices hvSlices Bg hBg hBg₀ src hSrc
    hT₀ hd₀ hκ₀ hI₀ hM₀' hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  obtain ⟨D,E,L,hD,hD',hL,hInitial,_,hTail⟩ := hCore hT ha hR hK hI hd hM₀ hKcurv
    hv hc hV hDv hC hM hBd hSmall hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd
    J F₀ Q G hGN hF₀ hOrd hcMeas hρCap hf hF
    hParam hα hκ hA hMρ hKγ hρSlices hRange hVol mγ hγ hKine hMin hMax hSound hcSlices hvSlices
    Bg hBg hBg₀ src hSrc hT₀ hd₀ hκ₀ hI₀ hM₀' hK₀ hA₀ hα₀ hc₀ hρ₀ hQ₀
  exact ⟨D,E,L,hD,hD',hL,hInitial,hTail⟩

end ChaplyginBlowup.Acoustic
