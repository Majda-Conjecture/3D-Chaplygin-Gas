import ChaplyginBlowup.AcousticOriginalFiniteTraceFromPredecessor
import ChaplyginBlowup.AcousticOriginalSourceBudgetBounds
import ChaplyginBlowup.AcousticSpatialEnergyOrderCost

/-! The acoustic part of the weighted one-order recurrence for the
actual same inverse, after recovery of its velocity. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxHeartbeats 40000000 in
/-- On the same Jacobi and acoustic solutions, use the recovered top
velocity bound and the actual original ordered pressure to estimate the
symmetric acoustic trace and the complete differentiated local energy. -/
theorem PhysicalInverseSpatialReadout.exists_acousticTrace_step_from_recovered_velocity_finite_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ dVel : ℕ) (hb : 5 ≤ b) :
    ∃ (δ : ℝ) (dStep : ℕ), 0 < δ ∧
    ∀ {T a R P κ : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → T ≤ R → ∀ {n : ℕ}, b ≤ n →
    ∀ {c β f f' : SpaceTime → ℝ} {v F Jsource L : SpaceTime → Space}
      {Fjac : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution L v (fun z => (c z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c v f' Jsource)
      (base : PhysicalInverseSpatialReadout J Y b) (prev : PhysicalInverseSpatialReadout J Y n),
    let τ := timeMeasure T
    let I := Ioo (0:ℝ) T
    let Ic := Icc (0:ℝ) T
    let m := n+1
    let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    ∀ {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
      {A : ∀ l : List Space, l.length ≤ m → MemLp (fun z : SpaceTime =>
        orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
      {H : spaceFirstL2 T}
      (D : AcousticFinitePressureSpatialData T m κ ρ hρ A Y.source H),
    ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)⁻¹)) (Prod.fst ⁻¹' I)) →
    (∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) (Prod.fst ⁻¹' I)) →
    (∀ (i : Fin 3) (k : List Space), k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' I)) →
    ContinuousOn γ (I ×ˢ (univ : Set Space)) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => c (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => v (s,x))) →
    (∀ s : Ic, ContDiff ℝ ∞ (fun x => γ (s,x))) →
    (∀ (s : Ic) x, c (s,x) ∈ Icc P⁻¹ P) →
    Measurable c → (∀ t, 0 < c (t,0)) →
    (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
    (∀ t ∈ Icc 0 T, ∀ x, alo ≤ c (t,x) ∧ c (t,x) ≤ ahi ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
    (∀ t ∈ I, ∀ x, v (t,-x) = -v (t,x)) →
    ∀ (Benv : ℝ → ℝ) (b₀ : ℝ),
    (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ Benv ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ Benv ‖x‖) →
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ Benv ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ Benv ‖x‖ ∧ ‖γ (t,x)‖ ≤ Benv ‖x‖) →
    Measurable Benv → AntitoneOn Benv (Ioi 0) → (∀ r, 0 ≤ Benv r) → (∀ r ≥ 0, Benv r ≤ b₀) →
    eLpNorm Benv 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    eLpNorm Benv 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
    T*(eLpNorm Benv 4 (volume.restrict (Ioi 0))).toReal^(4/3:ℝ) ≤ Qmax →
    ∀ (B W : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (max (m+2) (b+4)) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (max (m+1) (b+3)) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) → W [] = Y.energyTrace →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = J.velocity (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn I Y.state.p
      (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c f J.velocity z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v J.velocity F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) →
    MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T) →
    let 𝒟 := Fin m → Fin 3
    let w (i : 𝒟) := List.ofFn fun j => axis (i j)
    let src (k : ℕ) := weightedInverseSourceSobolevNorm X k
    let Bg (k : ℕ) := weightedInverseBackgroundSobolevNorm k B Γ E
    base.sobolevSize b ≤ P^a₀*src b →
    let rhs := src m+prev.sobolevSize n+Bg m*src b
    ‖spatialSobolevTraceSize U m‖ ≤ inverseStepFactor P n ^ dVel*rhs →
    let Mstep := inverseStepFactor P n ^ dStep*rhs
    ∃ V : List Space → Variables ℝ, V [] = Y.state ∧
      (∀ j (s : Ic), (fun x => (V j).kineticPair (s,x)) =ᵐ[volume] W j s) ∧
      ((⨆ t : Ic, familyKineticSliceNorm (fun i => V (w i)) t)+
        localEnergy τ (componentNorm fun i => (V (w i)).size) ≤ ENNReal.ofReal Mstep) ∧
      ∃ Z : List Space → Trace T EnergySpace,
        (∀ s, HasSpatialWeakDerivativesTo m (fun j => Z j s)) ∧
        (∀ s : Ic, (Y.energyTrace s : Space → AcousticFibre) =ᵐ[volume] fun x =>
          energyPairMap (((c (s,x))^2)⁻¹*(Z [] s x).fst,(Z [] s x).snd)) ∧
        ‖spatialSobolevTraceSize Z m‖ ≤ Mstep := by
  obtain ⟨δ,C,Cf,Cs₀,Cs₁,Cs₂,Cp₀,Cp₁,d,dρ,dKin,dLow,dSym,hδ,hC,hTrace⟩ :=
    PhysicalInverseSpatialReadout.exists_original_acousticTrace_bound_of_predecessor_finite_background basis ha hab hν hsub b a₀ hb
  obtain ⟨e,hSource⟩ := exists_original_acousticSourceCosts_le_stepFactor b a₀ d dρ dKin dLow dVel
    Cf Cs₀ Cs₁ Cs₂ Cp₀ Cp₁
  obtain ⟨dRad,hRadial⟩ := exists_acousticSpatialEnergy_fixedMoment_order_cost_bound ha hab hQmax hC a₀ e
  let j := dRad+dKin+dLow
  let dStep := dSym+(j+3)
  refine ⟨δ,dStep,hδ,?_⟩
  intro T a R P κ hT hR hP hα hTs hTR n hbn c β f f' v F Jsource L Fjac J Y base prev τ I Ic m ρ γ
    hρ A H D hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange hcM hOrigin hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B W Γ E U X hB hΓ hB₀' hΓ₀ hBLo hW hW₀ hU hU₀ hX hX₀ hMass hRaw hInv 𝒟 w src Bg hBase rhs hUhi Mstep
  obtain ⟨V,hV₀,hVRep,hVE,hWlo,hWhi,Z,hZ,hZRep,hZBound⟩ := hTrace hT hR hP hα hTs hbn J Y base prev D
    hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange hcM hOrigin hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ B W Γ E U X hB hΓ hB₀' hΓ₀ hBLo
    hW hW₀ hU hU₀ hX hX₀ hMass hRaw hInv hBase
  let Cρ := P^(dρ*(n+2))*Real.exp ((dρ:ℝ)*((n:ℝ)+2)^4)*rhs
  let Acoef (k : ℕ) := P^(4*(k+1))*Real.exp (8*((k:ℝ)+1)^3)*((3:ℝ)^k*(1+‖spatialSobolevTraceSize B k‖))
  let Strace (k : ℕ) := (3:ℝ)^(k+1)*(Real.sqrt T*‖spatialSobolevTraceSize W k‖)
  let Cflux := (2:ℝ)^(n+2)*Cf*(Acoef (n+2)*Strace b+Acoef b*Strace n)
  let Rw (k : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^k*(3:ℝ)^(k+1))*
    (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)))*‖acousticVectorInsert‖
  let Hext (k : ℕ) := ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm X k+
    Rw k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)
  let Cext := Hext m+(2:ℝ)^m*Cs₂*(Acoef m*((3:ℝ)^(b+1)*Hext b)+Acoef b*((3:ℝ)^(m+1)*Hext m))
  let Q (C₀ : ℝ) (k : ℕ) := C₀*((max 1 (R⁻¹))^(k+1)*acousticFeedbackDerivativeFactor a P k)*
    ((3:ℝ)^(k+1)*weightedInverseBackgroundSobolevNorm k B Γ E)
  let L₀ := |a| *(max 1 (R⁻¹))^(m+1)*(2:ℝ)^((m+1)^2)
  let S (C₀ C₁ : ℝ) (M : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre)
    (Z : List Space → Trace T EnergySpace) :=
    let V (j : List Space) := traceToLp hT.le (Z j)
    (2:ℝ)^m*C₁*Q C₀ m*‖timeSpatialWordControl V b‖+
      (2:ℝ)^m*(C₁*Q C₀ b+‖M‖*L₀)*‖timeSpatialWordControl V (m-1)‖
  let Ccomm := S Cs₀ Cs₁ staticScalarFeedbackMap W
  let U₁ (j : List Space) := acousticVectorInsert.compLeftContinuous ℝ Ic (U j)
  let V₀ := (3*P^d+P^d*(|a|/(2*R)))*(Real.sqrt T*‖spatialSobolevTraceSize U m‖)
  let Cpressure := Real.sqrt T*(‖acousticVectorL2‖*weightedInverseSourceSobolevNorm X m+V₀+Cρ+
    S Cp₀ Cp₁ staticPressureFeedbackMap W+S Cp₀ Cp₁ staticScalarFeedbackMap U₁)
  let amp := 2+3*Real.sqrt 3*((alo^2)⁻¹+3*ahi^2+1)*((n:ℝ)+1)
  let rate := (ahi+alo⁻¹+massEstimateConstant*(ahi+ahi^3))*(|a|/2)/R
  let L4 := (eLpNorm Benv 4 (volume.restrict (Ioi 0))).toReal
  let M := C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate)
  let cost := (3:ℝ)^m*(Real.sqrt T*(Cext+6*Cflux+Ccomm)+
    massEstimateConstant*(Cpressure+Real.sqrt T*(12*Cflux)))
  let N := inverseStepFactor P n
  let out := N^e*rhs
  have hPrev : 0 ≤ prev.sobolevSize n :=
    (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).1
  have hBg (k : ℕ) : 0 ≤ Bg k := by dsimp only [Bg,weightedInverseBackgroundSobolevNorm]; positivity
  have hSrc (k : ℕ) : 0 ≤ src k := weightedInverseSourceSobolevNorm_nonneg X k
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (hSrc m) hPrev) (mul_nonneg (hBg m) (hSrc b))
  have hN₂ : 2 ≤ N := hP.trans (le_inverseStepFactor hP n)
  have hN₁ : 1 ≤ N := one_le_two.trans hN₂
  have hN₀ : 0 ≤ N := zero_le_one.trans hN₁
  have hOut : 0 ≤ out := mul_nonneg (pow_nonneg hN₀ _) hRhs
  have hUlo := (base.velocity_norm_le_of_original_trace (by omega : b ≤ m) le_rfl U hU hU₀).trans
    (mul_le_mul_of_nonneg_left hBase (by positivity))
  have hUprev := prev.velocity_norm_le_of_original_trace (by omega : n ≤ m) le_rfl U hU hU₀
  obtain ⟨hFlux,hExt,hComm,hPressure⟩ := hSource hT hR hP hα hTs hbn B W Γ E U X hW hBLo
    (prev.sobolevSize n) hPrev hWlo hWhi hUlo hUprev hUhi
  have hCr : Cρ = N^dρ*rhs := by rw [inverseStepFactor_pow]
  have hPressure' : Cpressure ≤ out := by
    dsimp only [Cpressure]
    rw [hCr]
    exact hPressure
  let enlarged := (3:ℝ)^m*(Real.sqrt T*(out+6*out+out)+
    massEstimateConstant*(out+Real.sqrt T*(12*out)))
  have hCost : cost ≤ enlarged := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hExt
      (mul_le_mul_of_nonneg_left hFlux (by norm_num))) hComm) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add hPressure'
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFlux (by norm_num)) (Real.sqrt_nonneg _)))
        massEstimateConstant_pos.le)) (by positivity)
  have hMoment' : T*L4^(4/3:ℝ) ≤ Qmax := hMoment
  have hRadialCost : M*enlarged ≤ N^dRad*rhs := by
    rw [inverseStepFactor_pow]
    have hCoefficient : out ≤ P^(e*(n+2))*Real.exp ((e:ℝ)*((n:ℝ)+2)^4)*rhs := by
      dsimp only [out,N]
      rw [inverseStepFactor_pow]
    exact hRadial hT.le (zero_lt_one.trans_le hR) hTR ENNReal.toReal_nonneg hMoment' hP
      hα hTs hRhs hOut hOut hOut hOut n hCoefficient hCoefficient hCoefficient hCoefficient
  have hM : 0 ≤ M := mul_nonneg hC.le (Real.exp_nonneg _)
  have hME := (mul_le_mul_of_nonneg_left hCost hM).trans hRadialCost
  let K := N^j*rhs
  have hK : 0 ≤ K := mul_nonneg (pow_nonneg hN₀ _) hRhs
  have hLift {k : ℕ} (hk : k ≤ j) : N^k*rhs ≤ K :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN₁ hk) hRhs
  have hEnergyK : M*cost ≤ K := hME.trans (hLift (by dsimp only [j]; omega))
  have hPrevTerm : prev.sobolevSize n+Bg n*src b ≤ rhs := by
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (weightedInverseBackgroundSobolevNorm_monotone B Γ E (by omega : n ≤ m)) (hSrc b))).trans
    dsimp only [rhs]
    linarith only [hSrc m]
  have hKinFactor : P^(dKin*(n+1))*Real.exp ((dKin:ℝ)*((n:ℝ)+1)^4) ≤ N^dKin := by
    apply le_inverseStepFactor_pow_of_exponents (one_le_two.trans hP)
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (Nat.cast_nonneg _)
  have hKinK : P^(dKin*(n+1))*Real.exp ((dKin:ℝ)*((n:ℝ)+1)^4)*(prev.sobolevSize n+Bg n*src b) ≤ K :=
    (mul_le_mul hKinFactor hPrevTerm (add_nonneg hPrev (mul_nonneg (hBg n) (hSrc b))) (pow_nonneg hN₀ _)).trans
      (hLift (by dsimp only [j]; omega))
  have hLoK : Bg m*(P^dLow*src b) ≤ K := by
    rw [show Bg m*(P^dLow*src b) = P^dLow*(Bg m*src b) by ring]
    have hc : P^dLow ≤ N^dLow := pow_le_pow_left₀ (zero_le_two.trans hP) (le_inverseStepFactor hP n) _
    exact (mul_le_mul hc (le_add_of_nonneg_left (add_nonneg (hSrc m) hPrev))
      (mul_nonneg (hBg m) (hSrc b)) (pow_nonneg hN₀ _)).trans (hLift (by dsimp only [j]; omega))
  have hTwo : (2:ℝ)^m ≤ N := binaryPow_le_inverseStepFactor hP (by omega)
  have hTwice : N*(K+K) ≤ N^2*K := calc
    _ = (N*2)*K := by ring
    _ ≤ (N*N)*K := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₂ hN₀) hK
    _ = _ := by rw [pow_two]
  have hSum : N*(K+K)+K ≤ N^3*K := calc
    _ ≤ N^2*K+N^2*K := add_le_add hTwice (le_mul_of_one_le_left hK (one_le_pow₀ hN₁))
    _ = 2*(N^2*K) := by ring
    _ ≤ N*(N^2*K) := mul_le_mul_of_nonneg_right hN₂ (by positivity)
    _ = _ := by ring
  have hZstep : ‖spatialSobolevTraceSize Z m‖ ≤ Mstep := by
    apply hZBound.trans
    change _ ≤ N^dStep*rhs
    have hSymFactor : P^(dSym*(m+1))*Real.exp ((dSym:ℝ)*((m:ℝ)+1)^4) = N^dSym := by
      simpa only [m,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
        (inverseStepFactor_pow P n dSym).symm
    rw [hSymFactor]
    calc
      _ ≤ N^dSym*(N*(K+K)+K) := mul_le_mul_of_nonneg_left (add_le_add
        ((mul_le_mul_of_nonneg_left (add_le_add hKinK hEnergyK) (by positivity)).trans
          (mul_le_mul_of_nonneg_right hTwo (add_nonneg hK hK))) hLoK) (pow_nonneg hN₀ _)
      _ ≤ N^dSym*(N^3*K) := mul_le_mul_of_nonneg_left hSum (pow_nonneg hN₀ _)
      _ = (N^dSym*(N^j*N^3))*rhs := by dsimp only [K]; ring
      _ = _ := by dsimp only [dStep]; rw [pow_add N dSym (j+3),pow_add N j 3]
  have hRadLe : N^dRad*rhs ≤ Mstep := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hN₁ (by dsimp only [dStep,j]; omega)) hRhs
  refine ⟨V,hV₀,hVRep,?_,Z,hZ,hZRep,hZstep⟩
  exact hVE.trans ((ENNReal.ofReal_mul hM).symm.le.trans (ENNReal.ofReal_le_ofReal (hME.trans hRadLe)))

end ChaplyginBlowup.Acoustic
