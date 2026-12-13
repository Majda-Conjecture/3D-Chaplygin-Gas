import ChaplyginBlowup.AcousticFixedFluxEnergyInput
import ChaplyginBlowup.AcousticFixedFluxCoefficientCap
import ChaplyginBlowup.AcousticFixedScalarEnergyInput
import ChaplyginBlowup.AcousticFixedPressureEnergyInput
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
theorem exists_original_fixedAcousticSpatial_energy_with_explicit_growth
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    (b a₀ : ℕ) :
    ∃ (δ C : ℝ) (dFlux dExt dScalar dVelocity dPressure : ℕ), 0 < δ ∧ 0 < C ∧
    ∀ {T a R P κ : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 → ∀ {n : ℕ}, n < b →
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
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun j => Γ j s)) →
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
    let Cflux := (2:ℝ)^(n+2)*P^dFlux*(Real.sqrt T*‖spatialSobolevTraceSize W n‖)
    let Rw (k : ℕ) := ‖acousticScalarL2‖*((2:ℝ)^k*(3:ℝ)^(k+1))*
      (‖staticScalarFeedbackMap‖*(|a| * R⁻¹*(max 1 (R⁻¹))^k*(2:ℝ)^((k+1)^2)))*‖acousticVectorInsert‖
    let Hext (k : ℕ) := ‖acousticScalarL2‖*weightedInverseSourceSobolevNorm X k+
      Rw k*(Real.sqrt T*‖spatialSobolevTraceSize U k‖)
    let Cext := ((2:ℝ)^m*(3:ℝ)^(m+1))*((‖ContinuousLinearMap.mul ℝ ℝ‖*P^dExt)*Hext m)
    let Ccomm := (2:ℝ)^m*P^dScalar*‖timeSpatialWordControl (fun j => traceToLp hT.le (W j)) n‖
    let U₁ (j : List Space) := acousticVectorInsert.compLeftContinuous ℝ Ic (U j)
    let S (Z : List Space → Trace T EnergySpace) :=
      (2:ℝ)^m*P^dPressure*‖timeSpatialWordControl (fun j => traceToLp hT.le (Z j)) n‖
    let V₀ := (3*P^dVelocity+P^dVelocity*(|a|/(2*R)))*(Real.sqrt T*‖spatialSobolevTraceSize U m‖)
    let Cpressure := Real.sqrt T*(‖acousticVectorL2‖*weightedInverseSourceSobolevNorm X m+V₀+Cρ+S W+S U₁)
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
  obtain ⟨dFlux,hFluxCap⟩ := exists_fixed_acousticFluxCoefficient_cap b a₀
  obtain ⟨dExt,dScalar,hScalar⟩ := exists_original_fixedAcousticScalarEnergyInput basis b a₀
  obtain ⟨dVelocity,dPressure,hPressure⟩ := exists_original_fixedAcousticPressureEnergyInput basis b a₀
  refine ⟨δ,C,dFlux,dExt,dScalar,dVelocity,dPressure,hδ,hC,?_⟩
  intro T a R P κ hT hR hP ha' n hn c f f' v u F J Y τ μ I Ic m ρ γ hρ A H D hc hv hρWord hcWord hvWord hγ
    hcS hvS hγS hRange hLower hcM hOrigin hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄
    B W Γ E U X hB hΓ hBBase hΓBase hBLo hW hWBase hU hUBase hX hXBase hMass hRaw hInv Cρ hCρ 𝒟 w hDensityCost
    Cflux Rw Hext Cext Ccomm U₁ S V₀ Cpressure amp rate L4 M cost
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hO : I ×ˢ (univ : Set Space) = Prod.fst ⁻¹' I := by ext z; simp
  have hOpen : I ×ˢ (univ : Set Space) ⊆ Ic ×ˢ (univ : Set Space) :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hcI := hc.mono hOpen
  have hvI := hv.mono hOpen
  have hSpatial : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    let s : Ic := ⟨t,Ioc_subset_Icc_self ht⟩
    exact ⟨hcS s,hvS s⟩
  have hCap := hFluxCap hP c γ v hRange hcS hvS hγS B Γ E hB hΓ hBBase hΓBase hBLo
  obtain ⟨V,hVBase,hVS,hV,hRep,hDer,hFluxData⟩ := exists_original_fixedAcousticFluxEnergyInput_contDiffOne
    hT (pow_nonneg (zero_le_two.trans hP) dFlux) n Y B W (hO ▸ hcI) (hO ▸ hvI)
    hcWord hρWord hvWord hcS hvS
    (fun s l hl x => by
      have h := hCap s l (by omega) x
      exact ⟨h.1,h.2.1,h.2.2.1⟩)
    (fun s l d hl => hB s l d (by change l.length < n+1+2 at hl; omega)) hBBase hW hWBase
  obtain ⟨Dsym,Xscalar,G,_,_,_,_,hMass',hG,hGDer,hScalarData⟩ := hScalar (a := a) (f := f)
    hT hR hP ha' hn Y hRange hcS hvS hγS hγ B W Γ E U V X
    hB hΓ hBBase hΓBase hBLo hW hWBase hVBase hRep hU hX hUBase hXBase hMass
  have hXsnd := hXBase.mono fun _ ht => ht.mono fun _ hx => congrArg (fun y : AcousticFibre => y.snd) hx
  have hPData := hPressure (a := a) hT hR hP ha' hn Y D hRange hLower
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
  have hFluxPos : 0 ≤ Cflux := by dsimp only [Cflux]; positivity
  have hXPos := weightedInverseSourceSobolevNorm_nonneg X m
  have hPressurePos : 0 ≤ Cpressure := by
    dsimp only [Cpressure,V₀,S]
    positivity
  refine ⟨V,hVBase,hRep,?_⟩
  exact hEnergy (α := a) (B := Benv) (b₀ := b₀) hT hR₀ n V W G D.potential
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
