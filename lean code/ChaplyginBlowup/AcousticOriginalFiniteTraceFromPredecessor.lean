import ChaplyginBlowup.AcousticOriginalFiniteDifferentiatedEnergy
import ChaplyginBlowup.AcousticOriginalTraceOrderReadout
import ChaplyginBlowup.AcousticOriginalPressurePredecessorBudget

/-! Apply the original acoustic estimates with the density commutator and
lower acoustic norms supplied by the very same inverse predecessor. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxHeartbeats 23000000 in
/-- Insert the actual pressure density budget into the original energy
estimate and recover the symmetric acoustic pair at order `n+1`. The
call uses the given recovered trace of `J.velocity` in both equations. -/
theorem PhysicalInverseSpatialReadout.exists_original_acousticTrace_bound_of_predecessor_finite_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ (δ C Cf Cs₀ Cs₁ Cs₂ Cp₀ Cp₁ : ℝ) (d dρ dKin dLow dSym : ℕ), 0 < δ ∧ 0 < C ∧
    ∀ {T a R P κ : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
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
    let Cρ := P^(dρ*(n+2))*Real.exp ((dρ:ℝ)*((n:ℝ)+2)^4)*(src m+prev.sobolevSize n+Bg m*src b)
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
      ‖spatialSobolevTraceSize W b‖ ≤ P^dLow*src b ∧
      ‖spatialSobolevTraceSize W n‖ ≤ P^(dKin*(n+1))*Real.exp ((dKin:ℝ)*((n:ℝ)+1)^4)*
        (prev.sobolevSize n+Bg n*src b) ∧
      ∃ Z : List Space → Trace T EnergySpace,
        (∀ s, HasSpatialWeakDerivativesTo m (fun j => Z j s)) ∧
        (∀ s : Ic, (Y.energyTrace s : Space → AcousticFibre) =ᵐ[volume] fun x =>
          energyPairMap (((c (s,x))^2)⁻¹*(Z [] s x).fst,(Z [] s x).snd)) ∧
        ‖spatialSobolevTraceSize Z m‖ ≤ P^(dSym*(m+1))*Real.exp ((dSym:ℝ)*((m:ℝ)+1)^4)*
          ((2:ℝ)^m*(P^(dKin*(n+1))*Real.exp ((dKin:ℝ)*((n:ℝ)+1)^4)*
              (prev.sobolevSize n+Bg n*src b)+M*cost)+Bg m*(P^dLow*src b)) := by
  obtain ⟨δ,C,Cf,Cs₀,Cs₁,Cs₂,Cp₀,Cp₁,d,hδ,hC,hEnergy⟩ :=
    exists_original_acousticSpatial_energy_with_explicit_growth_finite_background basis ha hab hν hsub b a₀ hb
  obtain ⟨dρ,hPressure⟩ := PhysicalInverseSpatialReadout.exists_pressureDensityBudget_for_original_acousticEnergy
    basis b a₀ hb
  obtain ⟨dKin,dLow,hKinetic⟩ := PhysicalInverseSpatialReadout.exists_kineticTrace_predecessor_bounds basis b a₀ hb
  obtain ⟨dSym,hSymmetric⟩ := AcousticDriveSolution.exists_symmetricTrace_bound_of_kinetic_words basis b a₀ hb
  refine ⟨δ,C,Cf,Cs₀,Cs₁,Cs₂,Cp₀,Cp₁,d,dρ,dKin,dLow,dSym,hδ,hC,?_⟩
  intro T a R P κ hT hR hP hα hTs n hbn c β f f' v F Jsource L Fjac J Y base prev τ I Ic m ρ γ
    hρ A H D hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange hcM hOrigin hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄
    B W Γ E U X hB hΓ hBBase hΓBase hBLo hW hWBase hU hUBase hX hXBase hMass hRaw hInv 𝒟 w src Bg hBase Cρ
    Acoef Strace Cflux Rw Hext Cext Q L₀ S Ccomm U₁ V₀ Cpressure amp rate L4 M cost
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hBg (k : ℕ) : 1 ≤ Bg k := by
    dsimp only [Bg,weightedInverseBackgroundSobolevNorm]
    linarith only [norm_nonneg (spatialSobolevTraceSize B (k+2)),
      norm_nonneg (spatialSobolevTraceSize Γ (k+1)),norm_nonneg (spatialSobolevTraceSize E k)]
  have ha₀ : 1 ≤ a₀ := by
    by_contra! hz
    have hz' : a₀ = 0 := by omega
    have h3 : (3:ℝ) ≤ (3:ℝ)^(b+3) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 1 ≤ b+3)
    have h := (h3.trans (le_mul_of_one_le_right (by positivity) (hBg (b+2)))).trans hBLo
    rw [hz',pow_zero] at h
    norm_num at h
  have hP₀ : P ≤ P^a₀ := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_two.trans hP) ha₀
  have hRange' (s : Ic) (x : Space) : c (s,x) ∈ Icc (P^a₀)⁻¹ (P^a₀) :=
    ⟨(inv_anti₀ hPpos hP₀).trans (hRange s x).1,(hRange s x).2.trans hP₀⟩
  obtain ⟨hCρ,hρCost⟩ := hPressure hT hR hP hα hTs hbn J Y base prev hRange' hcS hvS hγS B Γ E
    hB hΓ hBBase hΓBase hBLo X hX hXBase hBase D hRaw hInv
  obtain ⟨V,hV₀,hVrep,hVE,hVTop⟩ := hEnergy (a := a) hT (zero_lt_one.trans_le hR) hP hbn Y D
    hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange (fun s x => (hRange' s x).1) hcM hOrigin hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ B W Γ E U X
    (fun s j l hj => hB s j l (hj.trans_le (le_max_left _ _)))
    (fun s j l hj => hΓ s j l (hj.trans_le (le_max_left _ _)))
    hBBase hΓBase hBLo hW hWBase hU hUBase hX hXBase hMass hRaw hInv Cρ hCρ hρCost
  obtain ⟨hWlo,hWhi⟩ := hKinetic hT hP hbn J Y base prev hRange hcS hvS hγS B W Γ E
    (fun s j l hj => hB s j l (hj.trans_le (max_le_max (by omega) le_rfl)))
    (fun s j l hj => hΓ s j l (hj.trans_le (max_le_max (by omega) le_rfl)))
    hBBase hΓBase hBLo (fun s j l hj => hW s j l (by omega)) hWBase X hBase
  have hTop (i : 𝒟) : ‖W ((List.ofFn i).map axis)‖ ≤ M*cost := by
    simpa only [w,List.map_ofFn,Function.comp_def] using hVTop i
  obtain ⟨Z,hZ,hZRep,hZcost⟩ := hSymmetric hT hP hbn Y hRange hcS hvS hγS B W Γ E
    hB hΓ hBBase hΓBase hBLo hW hWBase (M*cost) hTop
  have hP0 : 0 ≤ P := hPpos.le
  refine ⟨V,hV₀,hVrep,hVE,hWlo,hWhi,Z,hZ,hZRep,hZcost.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add hWhi le_rfl) (by positivity))
    (mul_le_mul_of_nonneg_left hWlo (zero_le_one.trans (hBg m)))) (by positivity)

end ChaplyginBlowup.Acoustic
