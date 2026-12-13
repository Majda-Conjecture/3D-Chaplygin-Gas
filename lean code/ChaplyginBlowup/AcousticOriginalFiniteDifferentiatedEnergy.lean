import ChaplyginBlowup.AcousticFiniteFluxEnergyInput
import ChaplyginBlowup.AcousticOriginalScalarEnergyInput
import ChaplyginBlowup.AcousticOriginalPressureEnergyInput
import ChaplyginBlowup.AcousticFiniteSpatialEnergyWithSource

/-! Apply the differentiated weighted energy inequality to the original drive. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxHeartbeats 55000000 in
/-- Apply the radial energy estimate to the actual ordered jets of `Y`.
The density bound is on the commutator of the original pressure data.
The weighted forcing, velocity trace, and the two original source equations
are shared by the scalar, pressure, and flux estimates. -/
theorem exists_original_acousticSpatial_energy_with_explicit_growth_finite_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ (δ C Cf Cs₀ Cs₁ Cs₂ Cp₀ Cp₁ : ℝ) (d : ℕ), 0 < δ ∧ 0 < C ∧
    ∀ {T a R P κ : ℝ} (hT : 0 < T), 0 < R → 2 ≤ P → ∀ {n : ℕ}, b ≤ n →
    ∀ {c f f' : SpaceTime → ℝ} {v u F J : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' J),
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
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
    (∀ (s : Ic) x, (P^a₀)⁻¹ ≤ c (s,x)) →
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
    ∀ (B W : List Space → Trace T EnergySpace)
      (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries))
      (U : List Space → Trace T SpatialL2) (X : List Space → TimeL2 T EnergySpace),
    (∀ s, HasSpatialWeakDerivativesTo (m+2) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (m+1) (fun j => Γ j s)) →
    (∀ s, (B [] s : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (s,x)-1,v (s,x))) →
    (∀ s, (Γ [] s : Space → ℝ) =ᵐ[volume] fun x => γ (s,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) B Γ E ≤ P^a₀ →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => W j s)) → W [] = Y.energyTrace →
    (∀ s, HasSpatialWeakDerivativesTo m (fun j => U j s)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le (U []) t x = u (t,x)) →
    HasTimeL2SpatialWeakDerivativesTo m X →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x =
      energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    WeakBalanceOn I Y.state.p
      (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v u F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) →
    ∀ (hInv : MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T)) (Cρ : ℝ), 0 ≤ Cρ →
    let 𝒟 := Fin m → Fin 3
    let w (i : 𝒟) := List.ofFn fun j => axis (i j)
    (∀ i, ‖spaceFirstSlabMultiplier hInv
      (spatialWeakCommutator (piolaSlabMultiplierTo m A) (fun j => D.raw j-D.gradient j) (w i))‖ ≤ Cρ) →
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
    ∃ V : List Space → Variables ℝ, V [] = Y.state ∧
      (∀ j (s : Ic), (fun x => (V j).kineticPair (s,x)) =ᵐ[volume] W j s) ∧
      ((⨆ t : Ic, familyKineticSliceNorm (fun i => V (w i)) t)+
        localEnergy τ (componentNorm fun i => (V (w i)).size) ≤ ENNReal.ofReal M*ENNReal.ofReal cost) ∧
      ∀ i, ‖W (w i)‖ ≤ M*cost := by
  obtain ⟨δ,C,hδ,hC,hEnergy⟩ := exists_weak_acousticSpatial_energy_with_explicit_growth_finite_background ha hab hν hsub
  obtain ⟨Cf,hCf,hFlux⟩ := exists_original_acousticFluxEnergyInput_contDiffOne
  obtain ⟨Cs₀,Cs₁,Cs₂,_,_,_,hScalar⟩ := exists_original_acousticScalarEnergyInput basis
  obtain ⟨d,Cp₀,Cp₁,hCp₀,hCp₁,hPressure⟩ := exists_original_acousticPressureEnergyInput basis b a₀ hb
  refine ⟨δ,C,Cf,Cs₀,Cs₁,Cs₂,Cp₀,Cp₁,d,hδ,hC,?_⟩
  intro T a R P κ hT hR hP n hbn c f f' v u F J Y τ μ I Ic m ρ γ hρ A H D hc hv hρWord hcWord hvWord hγ
    hcS hvS hγS hRange hLower hcM hOrigin hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄
    B W Γ E U X hB hΓ hBBase hΓBase hBLo hW hWBase hU hUBase hX hXBase hMass hRaw hInv Cρ hCρ 𝒟 w hDensityCost
    Acoef Strace Cflux Rw Hext Cext Q L₀ S Ccomm U₁ V₀ Cpressure amp rate L4 M cost
  have hO : I ×ˢ (univ : Set Space) = Prod.fst ⁻¹' I := by ext z; simp
  have hOpen : I ×ˢ (univ : Set Space) ⊆ Ic ×ˢ (univ : Set Space) :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hcI := hc.mono hOpen
  have hvI := hv.mono hOpen
  have hSpatial : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    let s : Ic := ⟨t,Ioc_subset_Icc_self ht⟩
    exact ⟨hcS s,hvS s⟩
  obtain ⟨V,hVBase,hVS,hV,hRep,hDer,hFluxData⟩ := hFlux hT hP hb hbn Y B W
    (hO ▸ hcI) (hO ▸ hvI) hcWord hρWord hvWord hcS hvS hRange hB hBBase hW hWBase
  obtain ⟨Dsym,Xscalar,G,_,_,_,_,hMass',hG,hGDer,hScalarData⟩ := hScalar (a := a) (f := f)
    hT hR hP hb (Nat.lt_succ_of_le hbn) Y hRange hcS hvS hγS hγ B W Γ E U V X
    hB hΓ hBBase hΓBase hW hWBase hVBase hRep hU hX hUBase hXBase hMass
  have hXsnd := hXBase.mono fun _ ht => ht.mono fun _ hx => congrArg (fun y : AcousticFibre => y.snd) hx
  have hPData := hPressure (a := a) hT hR hP (Nat.lt_succ_of_le hbn) Y D hRange hLower
    hcS hvS hγS B W Γ E U V X hB hΓ hBBase hΓBase hBLo hW hWBase hRep hV hU hUBase hX hXsnd hRaw hInv
  have hw (i : 𝒟) : (w i).length = m := List.length_ofFn
  have hw' (i : 𝒟) : (List.ofFn i).map axis = w i := by simp only [w,List.map_ofFn,Function.comp_def]
  have hPWords (i : 𝒟) := hPData (List.ofFn i) (by simp)
  have hSWords (i : 𝒟) := hScalarData (List.ofFn i) (by simp)
  simp only [hw'] at hPWords hSWords
  choose Jp Z hJp hZ hJpEq hZCost using hPWords
  choose Sscalar g hScalarEq hScalarNorm hg using fun i => (hSWords i).2
  have hPotential : WeakBalanceOn I (V []).potential 0
      (fun z => scalarFlux (c z) (v z) ((V []).q z) ((V []).p z)+(D.potential []).potential z) := by
    rw [hVBase,D.potential_base]
    exact Y.potential_equation
  have hExtPos : 0 ≤ Cext := (norm_nonneg (Xscalar (w (fun _ => 0)))).trans (hSWords _).1
  have hCommPos : 0 ≤ Ccomm := (norm_nonneg (g (fun _ => 0))).trans (hg _)
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hFluxPos : 0 ≤ Cflux := by dsimp only [Cflux,Acoef,Strace]; positivity
  have hXPos := weightedInverseSourceSobolevNorm_nonneg X m
  have hPressurePos : 0 ≤ Cpressure := by
    dsimp only [Cpressure,V₀,S,Q,L₀,acousticFeedbackDerivativeFactor,weightedInverseBackgroundSobolevNorm]
    positivity
  refine ⟨V,hVBase,hRep,?_⟩
  exact hEnergy (α := a) (B := Benv) (b₀ := b₀) hT hR n V W G D.potential
    (fun j hj => (hVS j hj.le).1) (fun i => hV (w i)) (fun i => (hVS (w i) (hw i).le).2)
    (fun i s => hRep (w i) s) hc hv hSpatial (fun k hk => hρWord k (by omega))
    (fun k hk => hcWord k (by omega)) (fun i k hk => hvWord i k (by omega)) hγ hcM hOrigin hDensity hBounds hOdd hDt hDx hBM hMono hBpos hB₀ hEnv hB₄
    hMass' hPotential
    (fun l e hl => ⟨(hDer l e hl).1,(hDer l e hl).2.1,hGDer l e hl,D.potential_spatial l e hl,(hDer l e hl).2.2⟩)
    (fun i => (hFluxData i).1) (fun i => (hFluxData i).2.1) (fun i => Jp i) Z
    (fun i => ⟨D.sobolev (w i) (hw i).le,hJp i⟩) hJpEq Xscalar Sscalar g hScalarEq hScalarNorm
    (fun i => (hG (w i)).aestronglyMeasurable.add (hFluxData i).2.2.2.1.aestronglyMeasurable)
    hFluxPos hExtPos hCommPos hPressurePos (fun i => (hFluxData i).2.2.1) (fun i => (hFluxData i).2.2.2)
    (fun i => ⟨hZ i,(hZCost i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_left (add_le_add_right (hDensityCost i) _) _) _) (Real.sqrt_nonneg T)))⟩)
    (fun i => (hSWords i).1) hg

end ChaplyginBlowup.Acoustic
