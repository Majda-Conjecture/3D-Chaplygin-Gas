import ChaplyginBlowup.WeightedSoundInverseReflection
import ChaplyginBlowup.WeightedPreparedJacobi
import ChaplyginBlowup.CoupledEnergyInverse
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! The weighted weak solution keeps the actual displacement, pressure,
and acoustic state of the ordinary inverse, evaluated at its Neumann
source. This identifies the solution used in the regularity argument. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace ContDiff InnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 5500000 in
theorem exists_weightedDensitySource_of_soundSource {T a R C : ℝ}
    {c f : SpaceTime → ℝ} {F : SpaceTime → Space} (hc : Measurable c) :
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let χ := conjugatingWeight a R
    (∀ᵐ z ∂μ, |(c z)⁻¹| ≤ C) →
    MemLp (fun z => χ z.2*f z) 2 μ → MemLp (fun z => χ z.2 • F z) 2 μ →
    ∃ D : SlabEnergy T,
      (D : SpaceTime → AcousticFibre) =ᵐ[μ] (fun z =>
        energyPairMap ((c z)⁻¹^2*(χ z.2*f z),χ z.2 • F z)) ∧
      ‖D‖ₑ ≤ ENNReal.ofReal (C^2+1)*eLpNorm
        (fun z => energyPairMap (χ z.2*f z,χ z.2 • F z)) 2 μ := by
  intro μ χ hC hf hF
  let g (z : SpaceTime) := (χ z.2*f z,χ z.2 • F z)
  have hg : MemLp g 2 μ := by
    refine (hf.norm.add hF.norm).mono' (hf.1.prodMk hF.1) (Eventually.of_forall fun z => ?_)
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hFibre : MemLp (fun z => energyPairMap (g z)) 2 μ :=
    energyPairMap.lipschitz.comp_memLp energyPairMap.map_zero hg
  let D₀ : SlabEnergy T := hFibre.toLp _
  obtain ⟨L,hL,hRep⟩ := exists_massToSoundDrive_L2 (T := T) (fun z => (c z)⁻¹)
    hc.inv.aestronglyMeasurable hC
  refine ⟨L D₀,?_,?_⟩
  · filter_upwards [hRep D₀,hFibre.coeFn_toLp] with z hz h₀
    change D₀ z = energyPairMap (g z) at h₀
    rw [hz,h₀]
    rfl
  · have h := ENNReal.ofReal_le_ofReal (L.le_of_opNorm_le hL D₀)
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C^2+1),ofReal_norm,ofReal_norm] at h
    simpa only [D₀,Lp.enorm_toLp,g] using h

set_option maxHeartbeats 7000000 in
/-- The curvature of the original inverse uses two joint derivatives of the
sound speed and velocity. The two enthalpy Hessians cancel in its readout. -/
theorem jacobiCurvature_continuousOn_of_sound_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 2 c O) (hv : ContDiffOn ℝ 2 v O) (hC : ∀ z ∈ O, c z ≠ 0) :
    ContinuousOn (jacobiCurvature (fun z => (c z)⁻¹) v) O := by
  let ρ (z : SpaceTime) := (c z)⁻¹
  let γ := relativeMassResidual ρ v
  let J := velocityJacobian v
  have hV₁ : ContDiffOn ℝ 1 v O := hv.of_le (by norm_num)
  have hJ : ContDiffOn ℝ 1 J O := velocityJacobian_contDiffOn_one_of_two hO hv
  have hD : ContinuousOn (materialDerivative v J) O := by
    have hF : ContinuousOn (fderiv ℝ J) O :=
      (hJ.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
    exact hF.clm_apply (continuousOn_const.prodMk hv.continuousOn)
  have hΓ : ContinuousOn γ O := by
    have hDiv := (spatialDivergence_contDiffOn_one_of_two hO hv).continuousOn
    have hRate := (materialDerivative_contDiffOn_one_of_two hO hV₁ hc).continuousOn
    apply (hDiv.sub (hRate.div hc.continuousOn hC)).congr
    intro z hz
    exact relativeMassResidual_inv_sound
      ((hc.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)) (hC z hz)
  have hEq (z : SpaceTime) (hz : z ∈ O) :
      jacobiCurvature ρ v z = γ z • J z-(materialDerivative v J z+J z*J z) := by
    have hM := materialVelocityJacobian_eq_momentumResidual_of_contDiffTwo hO hv hc hz
    change materialDerivative v J z = velocityJacobian (momentumResidual ρ v) z-
      velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z-J z*J z at hM
    have hE : velocityJacobian (momentumResidual ρ v) z = materialDerivative v J z+
        velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z+J z*J z := by
      rw [hM]
      abel
    change velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z+γ z • J z-
      velocityJacobian (momentumResidual ρ v) z = _
    rw [hE]
    abel
  exact ((hΓ.smul hJ.continuousOn).sub (hD.add (hJ.continuousOn.mul hJ.continuousOn))).congr hEq

set_option maxHeartbeats 16000000 in
theorem exists_weightedCoupledComponents_of_contDiffTwo_of_max_with_reflection {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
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
    ∃ (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖L‖ ≤ 2*I ∧
      (∀ (_hcEven : ∀ t ∈ Icc (0:ℝ) T, ∀ x, c (t,-x) = c (t,x))
        (_hvOdd : ∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x)),
        (∀ f, soundTraceReflection T (G f) = G (soundSlabReflection T f)) →
        ∀ f, soundTraceReflection T (L f) = L (soundSlabReflection T f)) ∧
      ∀ D : SlabEnergy T,
      let U := L D
      let D' := D+E U
      let W := jointEnergyTrace hT.le U
      let F (z : SpaceTime) := (χ z.2)⁻¹ • (D z).snd
      let f (z : SpaceTime) := c z^2*((χ z.2)⁻¹*(D z).fst)
      let S := J (Q D')
      ‖D'‖ ≤ 2*‖D‖ ∧ acousticScalarL2 (U (leftEndpoint hT.le)) = 0 ∧
      IsWeakChaplyginPair T c v (fun z => (χ z.2)⁻¹*(D z).fst) F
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
    J F₀ Q G hGN hF₀ hOrd
  have hσ : slabVolume T = σ := slabVolume_eq_prod T
  let O := slabInterior T
  have hO : IsOpen (O : Set SpaceTime) := O.isOpen
  have hC₀ (z : SpaceTime) (hz : z ∈ O) : c z ≠ 0 :=
    (inv_pos.mp (hd.trans_le (hLo z.1 hz.1 z.2))).ne'
  have hCurvM : AEStronglyMeasurable (jacobiCurvature ρ v) (slabVolume T) :=
    (jacobiCurvature_continuousOn_of_sound_contDiffTwo hO hc hv hC₀).aestronglyMeasurable hO.measurableSet
  let g (z : SpaceTime) := conjugatingLogGradient a R z.2
  have hg : Continuous g := (conjugatingLogGradient_contDiff a hR).continuous.comp continuous_snd
  have hVb : ∀ᵐ z ∂slabVolume T, ‖v z‖ ≤ Kcap := by
    rw [hσ]
    filter_upwards [hBd] with z hz
    exact (le_add_of_nonneg_right ((abs_nonneg _).trans (le_max_right _ _))).trans hz
  let b₀ := Kcap*(|a|/(2*R))
  have hb₀ : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  let B₀ (z : SpaceTime) := b z • (1:Space →L[ℝ] Space)
  have hBm : AEStronglyMeasurable B₀ (slabVolume T) :=
    (hV.1.inner (𝕜 := ℝ) hg.aestronglyMeasurable).smul aestronglyMeasurable_const
  have hBb : ∀ᵐ z ∂slabVolume T, ‖B₀ z‖ ≤ b₀ := by
    filter_upwards [hVb] with z hz
    have hgb := (conjugatingWeight_log_gradient_bounds a hR z.2).1
    have h := (abs_real_inner_le_norm (v z) (g z)).trans
      (mul_le_mul hz hgb (norm_nonneg _) hK)
    have hid : ‖(1:Space →L[ℝ] Space)‖ ≤ 1 := norm_id_le
    change ‖b z • (1:Space →L[ℝ] Space)‖ ≤ b₀
    rw [norm_smul,Real.norm_eq_abs]
    exact ((mul_le_mul_of_nonneg_left hid (abs_nonneg _)).trans_eq (mul_one _)).trans h
  have hMassAc : μ ≪ slabVolume T := withDensity_absolutelyContinuous _ _
  have hDvμ := memLp_top_of_bound (hDv.1.mono_ac hMassAc) M (hMassAc.ae_le hDvBd)
  have hbμ := memLp_top_of_bound (hBm.mono_ac hMassAc) b₀ (hMassAc.ae_le hBb)
  have hXq := quasiMeasurePreserving_flowLift_volume hPres hWm hWpos
  obtain ⟨K,_,hKrep⟩ := exists_pulledSlabOperator hKcurv hXq hCurvM hCurvBd
  obtain ⟨B,_,hBrep⟩ := exists_pulledSlabOperator hb₀ hXq hBm hBb
  obtain ⟨N,_,hNrep⟩ := exists_pulledSlabOperator hM₀ hXq hDv.1 hDvBd
  have hInverse := exists_weightedChaplyginEnergyInverse_of_contDiffTwo_of_max_with_equations
    hT ha hR hK hI c v hv hV hDv hC hM hBd G hGN hSmall
    (fun D => ⟨(hOrd D).1,(hOrd D).2.1⟩)
  rcases hInverse with ⟨E,L,hL,_,hError,hFixedPoint,hWeighted⟩
  have hReflection hcEven hvOdd hG :=
    weightedSoundInverse_commutes_reflection hT.le hR c v hcEven hvOdd G L E hError hG hFixedPoint
  refine ⟨E,L,hL,hReflection,?_⟩
  intro D U D' W F f S
  obtain ⟨hNorm,hFixed,hInitial,hE,hPair⟩ := hWeighted D
  obtain ⟨Y,hQ,hW⟩ := (hOrd D').2.2
  change ((jointEnergyTrace hT.le (G D') : SlabEnergy T) : SpaceTime → AcousticFibre) =ᵐ[σ] _ at hW
  have hLU : G D' = U := hFixed.symm
  rw [hLU] at hW
  have hIoo : ∀ᵐ z ∂σ, z.1 ∈ Ioo 0 T := by
    rw [← hσ]
    exact (ae_restrict_mem (measurableSet_Ioo.prod
      (MeasurableSet.univ : MeasurableSet (univ : Set Space)))).mono fun _ hz => hz.1
  have hSource : (D : SpaceTime → AcousticFibre) =ᵐ[σ]
      (fun z => energyPairMap ((c z)⁻¹^2*χ z.2*f z,χ z.2 • F z)) := by
    filter_upwards [hIoo] with z hz
    have hzC : c z ≠ 0 := (inv_pos.mp (hd.trans_le (hLo z.1 hz z.2))).ne'
    have hzχ : χ z.2 ≠ 0 := (conjugatingWeight_pos a R z.2).ne'
    have h₁ : (c z)⁻¹^2*χ z.2*f z = (D z).fst := by
      dsimp only [f]
      field_simp [hzC,hzχ] <;> ring
    have h₂ : χ z.2 • F z = (D z).snd := by
      dsimp only [F]
      rw [smul_smul,mul_inv_cancel₀ hzχ,one_smul]
    rw [h₁,h₂]
    change D z = WithLp.toLp 2 (WithLp.ofLp (D z))
    exact (WithLp.toLp_ofLp 2 (D z)).symm
  have hPhysical := OrdinaryJacobiSolution.read_weightedFixedPoint_of_contDiffOne a R F hd (hc.of_le (by norm_num)) hLo hρ hHalf U E D S Y
      hSource hE hW (hF₀ D') hQ hPres hWm hWpos P hP K B N hKrep hBrep hNrep hDvμ hbμ
  rcases hPhysical with ⟨H,hH,hLabel,hMom,hMass,hScalar⟩
  exact ⟨hNorm,hInitial,hPair,Y,H,hW,hH,hLabel,hMom,hMass,hScalar⟩

set_option maxHeartbeats 16000000 in
theorem exists_weightedCoupledComponents_of_contDiffTwo_of_max {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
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
    ∃ (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖L‖ ≤ 2*I ∧
      ∀ D : SlabEnergy T,
      let U := L D
      let D' := D+E U
      let W := jointEnergyTrace hT.le U
      let F (z : SpaceTime) := (χ z.2)⁻¹ • (D z).snd
      let f (z : SpaceTime) := c z^2*((χ z.2)⁻¹*(D z).fst)
      let S := J (Q D')
      ‖D'‖ ≤ 2*‖D‖ ∧ acousticScalarL2 (U (leftEndpoint hT.le)) = 0 ∧
      IsWeakChaplyginPair T c v (fun z => (χ z.2)⁻¹*(D z).fst) F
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
    J F₀ Q G hGN hF₀ hOrd
  obtain ⟨E,L,hL,_,hReadout⟩ := exists_weightedCoupledComponents_of_contDiffTwo_of_max_with_reflection
    hT ha hR hK hI hd hM₀ hKcurv hv hc hV hDv hC hM hBd hSmall
    hLo hρ hHalf hPres hWm hWpos P hP hDvBd hCurvBd J F₀ Q G hGN hF₀ hOrd
  exact ⟨E,L,hL,hReadout⟩

theorem exists_weightedCoupledComponents_of_contDiffTwo {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v (slabInterior T)) (hc : ContDiffOn ℝ 2 c (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T)) (hDv : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hC : MemLp (fun z => c z^3) ⊤ (slabVolume T))
    (hM : AEStronglyMeasurable (physicalWeightError a R c v) ((timeMeasure T).prod volume))
    (hBd : ∀ᵐ z ∂(timeMeasure T).prod (volume : Measure Space), ‖v z‖+|c z|^3+|(c z)⁻¹| ≤ Kcap) :
    type_of% (exists_weightedCoupledComponents_of_contDiffTwo_of_max (X := X) hT ha hR hK hI hd hM₀ hKcurv hv hc hV hDv hC hM (physicalWeightBound_of_sum hBd)) :=
  exists_weightedCoupledComponents_of_contDiffTwo_of_max (X := X) hT ha hR hK hI hd hM₀ hKcurv hv hc hV hDv hC hM (physicalWeightBound_of_sum hBd)

theorem exists_weightedCoupledComponents {T a R Kcap I d M Kcurv : ℝ} (hT : 0 < T)
    (ha : 0 ≤ a) (hR : 0 < R) (hK : 0 ≤ Kcap) (hI : 0 ≤ I) (hd : 0 < d)
    (hM₀ : 0 ≤ M) (hKcurv : 0 ≤ Kcurv)
    {X v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v (slabInterior T)) (hc : ContDiffOn ℝ ∞ c (slabInterior T))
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
    ∃ (E : Trace T EnergySpace →L[ℝ] SlabEnergy T)
      (L : SlabEnergy T →L[ℝ] Trace T EnergySpace), ‖L‖ ≤ 2*I ∧
      ∀ D : SlabEnergy T,
      let U := L D
      let D' := D+E U
      let W := jointEnergyTrace hT.le U
      let F (z : SpaceTime) := (χ z.2)⁻¹ • (D z).snd
      let f (z : SpaceTime) := c z^2*((χ z.2)⁻¹*(D z).fst)
      let S := J (Q D')
      ‖D'‖ ≤ 2*‖D‖ ∧ acousticScalarL2 (U (leftEndpoint hT.le)) = 0 ∧
      IsWeakChaplyginPair T c v (fun z => (χ z.2)⁻¹*(D z).fst) F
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
            weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) :=
  exists_weightedCoupledComponents_of_contDiffTwo hT ha hR hK hI hd hM₀ hKcurv
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hc.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hV hDv hC hM hBd hSmall

end ChaplyginBlowup.Acoustic
