import ChaplyginBlowup.AcousticOriginalFiniteOrderStep
import ChaplyginBlowup.AcousticOriginalOrderStepInputs
import ChaplyginBlowup.WeightedInverseOrderBudget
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
original acoustic drive. Together with the recovered velocity and corrected
kinematics of the same Jacobi solution, this gives the full one-order bound. -/
theorem PhysicalInverseSpatialReadout.exists_original_inverse_step_of_recovered_fields_finite_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ dVel : ℕ) (hb : 5 ≤ b) :
    ∃ (δ : ℝ) (dStep : ℕ), 0 < δ ∧
    ∀ {T a R P : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → T ≤ R → ∀ {n : ℕ}, b ≤ n →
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
      (base : PhysicalInverseSpatialReadout J Y b) (prev : PhysicalInverseSpatialReadout J Y n),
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
    (∀ s, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun j => Γ j s)) →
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
    let Bg (k : ℕ) := weightedInverseBackgroundSobolevNorm k B Γ E
    base.sobolevSize b ≤ P^a₀*src b →
    let rhs := src m+prev.sobolevSize n+Bg m*src b
    ∀ (rate disp : List Space → spaceFirstL2 T), HasSpatialWeakDerivativesTo m rate →
    HasSpatialWeakDerivativesTo m disp →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (rate []) t x = J.kinematics.Dξ (t,x)-
        relativeMassResidual (fun z => (c' z)⁻¹) v' (t,x) • J.kinematics.ξ (t,x) ∧
      (slabSpatialSlices T).symm (disp []) t x = J.kinematics.ξ (t,x)) →
    let rMass := ∫ t, lpNorm (fun x => relativeMassResidual (fun z => (c' z)⁻¹) v' (t,x)) ∞
      (volume : Measure Space) ∂τ
    let velocityCost := ‖spatialSobolevTraceSize U m‖+labelTimeSobolevNorm rate m+
      (Real.pi/T*Real.exp (-rMass/2))*labelTimeSobolevNorm disp m
    velocityCost ≤ P^(dVel*(m+1))*Real.exp ((dVel:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)))*rhs →
    let Mstep := inverseStepFactor P n ^ dStep*rhs
    ∃ (W : List Space → Trace T EnergySpace) (V : List Space → Variables ℝ),
      W [] = Y.energyTrace ∧ (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) ∧ V [] = Y.state ∧
      (∀ j (s : Ic), (fun x => (V j).kineticPair (s,x)) =ᵐ[volume] W j s) ∧
      ((⨆ t : Ic, familyKineticSliceNorm (fun i => V (w i)) t)+
        localEnergy τ (componentNorm fun i => (V (w i)).size) ≤ ENNReal.ofReal Mstep) ∧
      ∃ top : PhysicalInverseSpatialReadout J Y m,
        top.sobolevSize m ≤ inverseStepFactor P n ^ dStep*(src m+top.sobolevSize n+Bg m*src b) := by
  obtain ⟨δa,dAc,hδa,hStep⟩ := PhysicalInverseSpatialReadout.exists_acousticTrace_step_from_recovered_velocity_finite_background
    basis ha hab hν hsub hQmax b a₀ dVel hb
  obtain ⟨δz,hδz,hEstZero⟩ := finite_background_zero_drive_energy ha hab hν hsub
  let δ := min δa δz
  let dStep := max dVel dAc+1
  refine ⟨δ,dStep,lt_min hδa hδz,?_⟩
  intro T a R P hT hR hP hα hTs hTR n hbn c v hc hv hCm hVm cMin hMin hLower
    C V Kc Kv hC hV hKc hKv Lc Lv Ldc Ldv hLc hLv hLdc hLdv c' v'
    β f f' F Jsource L Fjac J Y base prev hfDrive hJDrive τ I Ic m ρ γ
    hcClosed hvClosed hcWords hvWords hγ hcS hvS hγS hRange hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B Γ E U X hB hΓ hBbase hΓbase hBLo hU hU₀ hX hX₀ hMass hPressure 𝒟 w src Bg hBase rhs rate disp hRate hDisp hKinem rMass velocityCost hVel Mstep
  have hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2 :=
    fun t => (hDensity t).mono fun _ h => h.trans annularDensityThreshold_le_half
  have hm : 5 ≤ m := by omega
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
  obtain ⟨W,hρ,A,H,D,hW₀,hW,hRaw,hInv⟩ := Y.exists_original_orderStep_inputs_of_recovered_velocity_contDiffOne basis
    (a := a) (f := f) (u := J.velocity) (F := F) hT (zero_lt_one.trans_le hR) hm c v
    hc hv hCc hVc hCm hVm hMin hLower hC hV hKc hKv hLc hLv hLdc hLdv hSmall hfDrive hJDrive hZero
    hcClosed.continuousOn hγ hcS hvS hγS B Γ U X
    (fun s l e hl => hB s l e (hl.trans_le (le_max_left _ _)))
    (fun s l e hl => hΓ s l e (hl.trans_le (le_max_left _ _))) hBbase hΓbase hU hU₀ hX hX₀ hMass hPressure
  let N := inverseStepFactor P n
  have hN₂ : 2 ≤ N := hP.trans (le_inverseStepFactor hP n)
  have hN₁ : 1 ≤ N := one_le_two.trans hN₂
  have hN₀ : 0 ≤ N := zero_le_one.trans hN₁
  have hF (k : ℕ) : 0 ≤ src k := weightedInverseSourceSobolevNorm_nonneg X k
  have hBg : 0 ≤ Bg m := by dsimp only [Bg,weightedInverseBackgroundSobolevNorm]; positivity
  have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).1
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (hF m) hPrev) (mul_nonneg hBg (hF b))
  have hCubic : P^(dVel*(m+1))*Real.exp ((dVel:ℝ)*(((m:ℝ)+1)^3*Real.log ((m:ℝ)+2))) ≤ N^dVel := by
    have hIndex : (m:ℝ)+1 = (n:ℝ)+2 := by dsimp only [m]; push_cast; ring
    have hIndex' : (m:ℝ)+2 = ((n:ℝ)+2)+1 := by dsimp only [m]; push_cast; ring
    have hNum : 1 ≤ (n:ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
    have hExponent := weightedInverse_loss_le_fourthPower (A := (dVel:ℝ)) (B := 0) hNum
      (Nat.cast_nonneg _) le_rfl
    rw [inverseStepFactor_pow,hIndex,hIndex']
    exact mul_le_mul_of_nonneg_left (by simpa only [zero_mul,add_zero,mul_assoc] using hExponent)
      (pow_nonneg (zero_le_two.trans hP) _)
  have hVelocity : velocityCost ≤ N^dVel*rhs := hVel.trans (mul_le_mul_of_nonneg_right hCubic hRhs)
  have hRate₀ : 0 ≤ labelTimeSobolevNorm rate m := labelTimeSobolevNorm_nonneg _ _
  have hDisp₀ : 0 ≤ (Real.pi/T*Real.exp (-rMass/2))*labelTimeSobolevNorm disp m :=
    mul_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (Real.exp_nonneg _)) (labelTimeSobolevNorm_nonneg _ _)
  have hUhi : ‖spatialSobolevTraceSize U m‖ ≤ N^dVel*rhs :=
    ((le_add_of_nonneg_right hRate₀).trans (le_add_of_nonneg_right hDisp₀)).trans hVelocity
  obtain ⟨Va,hVaBase,hVaRep,hVaEnergy,Z,hZ,hZRep,hBound⟩ := hStep hT hR hP hα hTs hTR hbn J Y base prev
    D hcClosed hvClosed hρWords hc₃Words hvProjWords hγ hcS hvS hγS hRange hCm (fun t => hMin.trans_le (hLower t 0)) hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnvA hB₄ hMoment B W Γ E U X hB hΓ hBbase hΓbase hBLo
    hW hW₀ hU hU₀ hX hX₀ hMass hRaw hInv hBase hUhi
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
  have hNorm : top.sobolevSize m ≤ velocityCost+‖spatialSobolevTraceSize Z m‖ := by
    dsimp only [top,PhysicalInverseSpatialReadout.sobolevSize,weightedInversePhysicalSobolevNorm,velocityCost]
    have he := norm_coupledSobolevTraceSize_le m U Z
    linarith only [he]
  have hAc := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN₁ (le_max_right dVel dAc)) hRhs
  have hVe := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN₁ (le_max_left dVel dAc)) hRhs
  have hSum : N^dVel*rhs+N^dAc*rhs ≤ Mstep := calc
    _ ≤ N^(max dVel dAc)*rhs+N^(max dVel dAc)*rhs := add_le_add hVe hAc
    _ = (2*N^(max dVel dAc))*rhs := by ring
    _ ≤ _ := by
      change _ ≤ N^(max dVel dAc+1)*rhs
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN₂ (pow_nonneg hN₀ _)) hRhs
  have hLift : N^dAc*rhs ≤ Mstep := hAc.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN₁ (Nat.le_succ _)) hRhs)
  have hPrevEq : top.sobolevSize n = prev.sobolevSize n :=
    top.sobolevSize_eq prev (by omega) le_rfl (fun t x => (hMin.trans_le (hLower t x)).ne')
  refine ⟨W,Va,hW₀,hW,hVaBase,hVaRep,hVaEnergy.trans (ENNReal.ofReal_le_ofReal hLift),top,?_⟩
  rw [hPrevEq]
  exact hNorm.trans ((add_le_add hVelocity hBound).trans hSum)

end ChaplyginBlowup.Acoustic
