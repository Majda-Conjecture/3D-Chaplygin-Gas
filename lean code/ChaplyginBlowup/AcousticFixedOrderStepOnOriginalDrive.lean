import ChaplyginBlowup.AcousticOriginalFixedTracePolynomialStep
import ChaplyginBlowup.AcousticOriginalOrderStepInputs
import ChaplyginBlowup.AcousticSpatialCoefficientWordsC1
import ChaplyginBlowup.AcousticFiniteZeroDriveEnergy

/-! Apply the acoustic order estimate with the ordered fields obtained
from the actual original drive, after recovery of the same velocity. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev _root_.ChaplyginBlowup.Dyadic

set_option maxHeartbeats 22500000 in
/-- Construct the finite ordered fields and their pressure on the selected
original acoustic drive. The returned readout preserves the given recovered velocity and corrected
kinematics of the same Jacobi solution for subsequent fixed-order assembly. -/
theorem PhysicalInverseSpatialReadout.exists_original_fixed_step_of_recovered_fields
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ : ℕ) :
    ∃ (δ : ℝ) (dStep : ℕ), 0 < δ ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → T ≤ R → ∀ {n : ℕ}, n < b →
    ∀ (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (_hc : ∀ t, ContDiff ℝ 1 (c t)) (_hv : ∀ t, ContDiff ℝ 1 (v t))
    (_hCm : Measurable (Function.uncurry c)) (_hVm : Measurable (Function.uncurry v))
    {cMin : ℝ} (_hMin : 0 < cMin) (_hLower : ∀ t x, cMin ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (_hC : ∀ t x, |c t x| ≤ C) (_hV : ∀ t x, ‖v t x‖ ≤ V)
    (_hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (_hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (_hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (_hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (_hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (_hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s),
    let c' := Function.uncurry c
    let v' := Function.uncurry v
    ∀ {β f f' : SpaceTime → ℝ} {F Jsource L : SpaceTime → Space}
      {Fjac : MassSlabL2 T (fun z => (c' z)⁻¹)}
      (J : OrdinaryJacobiSolution L v' (fun z => (c' z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c' v' f' Jsource)
      (prev : PhysicalInverseSpatialReadout J Y n),
    MemLp f' 2 (labelSlabMeasure T) → MemLp Jsource 2 (labelSlabMeasure T) →
    let τ := timeMeasure T
    let I := Ioo (0:ℝ) T
    let Ic := Icc (0:ℝ) T
    let m := n+1
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c' z/c' z
    ContDiffOn ℝ 1 c' (Ic ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ 1 v' (Ic ×ˢ (univ : Set Space)) →
    (∀ k : List Space, k.length ≤ n+2 →
      ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) c') (Prod.fst ⁻¹' I)) →
    (∀ k : List Space, k.length ≤ n+2 →
      ContDiffOn ℝ 1 (orderedDerivative (spacetimeSpatialWord k) v') (Prod.fst ⁻¹' I)) →
    ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => c' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => v' (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    (∀ (s : Ic) x, c' (s,x) ∈ Icc P⁻¹ P) →
    (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ Ic, ∀ x, alo ≤ c' (t,x) ∧ c' (t,x) ≤ ahi ∧ ‖v' (t,x)‖ ≤ ν*c' (t,x)) →
    (∀ t ∈ I, ∀ x, v' (t,-x) = -v' (t,x)) →
    ∀ (Benv : ℝ → ℝ) (b₀ : ℝ),
    (∀ t ∈ I, ∀ x, |timePartial c' (t,x)| ≤ Benv ‖x‖ ∧ ‖fderiv ℝ v' (t,x) (1,0)‖ ≤ Benv ‖x‖) →
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c' (t,y)) x‖ ≤ Benv ‖x‖ ∧
      ‖fderiv ℝ (fun y => v' (t,y)) x‖ ≤ Benv ‖x‖ ∧ ‖γ (t,x)‖ ≤ Benv ‖x‖) →
    Measurable Benv → AntitoneOn Benv (Ioi 0) → (∀ r, 0 ≤ Benv r) → (∀ r ≥ 0, Benv r ≤ b₀) →
    eLpNorm Benv 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    eLpNorm Benv 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
    T*(eLpNorm Benv 4 (volume.restrict (Ioi 0))).toReal^(4/3:ℝ) ≤ Qmax →
    ∀ (B : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c' (s,x)-1,v' (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = J.velocity (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn I Y.state.p
      (fun z => vectorFlux (c' z) (v' z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c' f J.velocity z+weightedScalarOperator a R c' γ v' z (Y.state.p z,Y.state.q z)) →
    IsMassSource τ ρ (fun z => weightedPressureBase a R v' J.velocity F γ z+
      weightedPressureOperator a R c' v' z (Y.state.p z,Y.state.q z)) Y.source →
    let 𝒟 := Fin m → Fin 3
    let w (i : 𝒟) := List.ofFn fun j => axis (i j)
    let src (k : ℕ) := weightedInverseSourceSobolevNorm X k
    ∀ (rate disp : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m rate →
    HasSpatialWeakDerivativesTo m disp →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (rate []) t x = J.kinematics.Dξ (t,x)-
        relativeMassResidual (fun z => (c' z)⁻¹) v' (t,x) • J.kinematics.ξ (t,x) ∧
      (slabSpatialSlices T).symm (disp []) t x = J.kinematics.ξ (t,x)) →
    let Mstep := P^dStep*(src m+prev.sobolevSize n+‖spatialSobolevTraceSize U m‖)
    ∃ (W : List Space → Trace T EnergySpace) (V : List Space → Variables ℝ),
      W [] = Y.energyTrace ∧ (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) ∧ V [] = Y.state ∧
      (∀ j (s : Ic), (fun x => (V j).kineticPair (s,x)) =ᵐ[volume] W j s) ∧
      ((⨆ t : Ic, familyKineticSliceNorm (fun i => V (w i)) t)+
        localEnergy τ (componentNorm fun i => (V (w i)).size) ≤ ENNReal.ofReal Mstep) ∧
      ∃ top : PhysicalInverseSpatialReadout J Y m,
        top.velocity = U ∧ top.rate = rate ∧ top.displacement = disp ∧
        ‖spatialSobolevTraceSize top.acoustic m‖ ≤ Mstep := by
  obtain ⟨δa,dAc,hδa,hStep⟩ := PhysicalInverseSpatialReadout.exists_original_fixedAcousticTrace_polynomial_step
    basis ha hab hν hsub hQmax b a₀
  obtain ⟨δz,hδz,hEstZero⟩ := finite_background_zero_drive_energy ha hab hν hsub
  let δ := min δa δz
  refine ⟨δ,dAc,lt_min hδa hδz,?_⟩
  intro T a R P hT hR hP hα hTs hTR n hn c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y prev hfDrive hJDrive τ I Ic m ρ γ
    hcClosed hvClosed hcWords hvWords hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E U X hB hΓ hBbase hΓbase hBLo hU hU₀ hX hX₀ hMass hPressure 𝒟 w src rate disp hRate hDisp hKinem Mstep
  have hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2 :=
    fun t => (hDensity t).mono fun _ h => h.trans annularDensityThreshold_le_half
  have hm : 0 < m := by dsimp only [m]; omega
  have hOpen : (slabInterior T : Set SpaceTime) ⊆ Ic ×ˢ (univ : Set Space) :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hCc := hcClosed.mono hOpen
  have hVc := hvClosed.mono hOpen
  have hO : IsOpen (Prod.fst ⁻¹' I : Set SpaceTime) := isOpen_Ioo.preimage continuous_fst
  obtain ⟨hρWords,hc₃Words,hvProjWords⟩ := acoustic_flux_coefficient_words_of_spatialC1 hO
    (fun z _ => (hMin.trans_le (hLower z.1 z.2)).ne') hcWords hvWords
  have hEnvA := hEnv.trans (ENNReal.ofReal_le_ofReal (min_le_left δa δz))
  have hEnvZ := hEnv.trans (ENNReal.ofReal_le_ofReal (min_le_right δa δz))
  have hSpatial : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c' (t,x)) ∧ ContDiff ℝ ∞ (fun x => v' (t,x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    let s : Ic := ⟨t,Ioc_subset_Icc_self ht⟩
    exact ⟨hcS s,hvS s⟩
  have hZero (Z : AcousticDriveSolution T hT c' v' 0 0) :=
    hEstZero hT Z Benv b₀ hCm hcClosed hvClosed hγ hSpatial (fun t => hMin.trans_le (hLower t 0))
      hDensity hBounds hOdd hDt hDx hBM hMono hBpos hB₀ hEnvZ hB₄
  obtain ⟨W,hρ,A,H,D,hW₀,hW,hRaw,hInv⟩ := Y.exists_original_fixedOrderStep_inputs_of_recovered_velocity_contDiffOne basis
    (a := a) (f := f) (u := J.velocity) (F := F) hT (zero_lt_one.trans_le hR) hm c v
    hc hv hCc hVc hCm hVm hMin hLower hC hV hKc hKv hLc hLv hLdc hLdv hSmall hfDrive hJDrive hZero
    hcClosed.continuousOn hγ hcS hvS hγS B Γ U X
    (fun s l e hl => hB s l e (by dsimp only [m] at hl; omega))
    (fun s l e hl => hΓ s l e (by dsimp only [m] at hl; omega)) hBbase hΓbase hU hU₀ hX hX₀ hMass hPressure
  obtain ⟨Va,hVaBase,hVaRep,hVaEnergy,Z,hZ,hZRep,hBound⟩ := hStep hT hR hP hα hTs hTR hn J Y prev D
    hcClosed hvClosed hρWords hc₃Words hvProjWords hγ hcS hvS hγS hRange hCm
    (fun t => hMin.trans_le (hLower t 0)) hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnvA hB₄ hMoment B W Γ E U X hB hΓ hBbase hΓbase hBLo
    hW hW₀ hU hU₀ hX hX₀ hMass hPressure hRaw hInv
  let top : PhysicalInverseSpatialReadout J Y m := {
    velocity := U
    acoustic := Z
    rate := rate
    displacement := disp
    velocity_spatial := hU
    acoustic_spatial := hZ
    rate_spatial := hRate
    displacement_spatial := hDisp
    velocity_ae := hU₀
    acoustic_rep := hZRep
    kinematics_ae := hKinem
  }
  exact ⟨W,Va,hW₀,hW,hVaBase,hVaRep,hVaEnergy,top,rfl,rfl,rfl,hBound⟩

end ChaplyginBlowup.Acoustic
