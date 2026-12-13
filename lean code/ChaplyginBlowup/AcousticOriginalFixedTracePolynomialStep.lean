import ChaplyginBlowup.AcousticOriginalFixedTraceFromPredecessor
import ChaplyginBlowup.AcousticFixedSourceCosts
import ChaplyginBlowup.AcousticSourceOrderFactor
import ChaplyginBlowup.AcousticSpatialEnergyOrderCost

/-! Apply the original acoustic estimates with the density commutator and
lower acoustic norms supplied by the very same inverse predecessor. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz _root_.ChaplyginBlowup.Dyadic

set_option maxHeartbeats 36500000 in
/-- A fixed-order polynomial step for the same original acoustic drive.
The source cost retains the current velocity norm, the actual external
force, and the preceding physical solution norm. -/
theorem PhysicalInverseSpatialReadout.exists_original_fixedAcousticTrace_polynomial_step
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    {Qmax : ℝ} (hQmax : 0 ≤ Qmax) (b a₀ : ℕ) :
    ∃ (δ : ℝ) (d : ℕ), 0 < δ ∧
    ∀ {T a R P κ : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → T ≤ R → ∀ {n : ℕ}, n < b →
    ∀ {c β f f' : SpaceTime → ℝ} {v F Jsource L : SpaceTime → Space}
      {Fjac : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution L v (fun z => (c z)⁻¹) β Fjac)
      (Y : AcousticDriveSolution T hT c v f' Jsource)
      (prev : PhysicalInverseSpatialReadout J Y n),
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
    (∀ s, HasSpatialWeakDerivativesTo (b+4) (fun j => B j s)) →
    (∀ s, HasSpatialWeakDerivativesTo (b+3) (fun j => Γ j s)) →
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
    IsMassSource τ ρ (fun z => weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) Y.source →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      (slabSpatialSlices T).symm (D.raw []) t x = weightedPressureBase a R v J.velocity F γ (t,x)+
        weightedPressureOperator a R c v (t,x) (Y.state.p (t,x),Y.state.q (t,x))) →
    MemLp (fun z : SpaceTime => densityOperator (fun x => (ρ z.1 x)⁻¹) z.2)
      ∞ (labelSlabMeasure T) →
    let 𝒟 := Fin m → Fin 3
    let w (i : 𝒟) := List.ofFn fun j => axis (i j)
    let rhs := weightedInverseSourceSobolevNorm X m+prev.sobolevSize n+‖spatialSobolevTraceSize U m‖
    ∃ V : List Space → Variables ℝ, V [] = Y.state ∧
      (∀ j (s : Ic), (fun x => (V j).kineticPair (s,x)) =ᵐ[volume] W j s) ∧
      ((⨆ t : Ic, familyKineticSliceNorm (fun i => V (w i)) t)+
        localEnergy τ (componentNorm fun i => (V (w i)).size) ≤ ENNReal.ofReal (P^d*rhs)) ∧
      ∃ Z : List Space → Trace T EnergySpace,
        (∀ s, HasSpatialWeakDerivativesTo m (fun j => Z j s)) ∧
        (∀ s : Ic, (Y.energyTrace s : Space → AcousticFibre) =ᵐ[volume] fun x =>
          energyPairMap (((c (s,x))^2)⁻¹*(Z [] s x).fst,(Z [] s x).snd)) ∧
        ‖spatialSobolevTraceSize Z m‖ ≤ P^d*rhs := by
  obtain ⟨δ,C,dFlux,dExt,dScalar,dVelocity,dPressure,dρ,dTrace,hδ,hC,hTrace⟩ :=
    PhysicalInverseSpatialReadout.exists_original_fixedAcousticTrace_bound_of_predecessor basis ha hab hν hsub b a₀
  obtain ⟨e,hCost⟩ := exists_original_fixedAcousticSourceCosts_le_pow b a₀ dFlux dExt dScalar dVelocity dPressure dρ dTrace
  obtain ⟨dRad,hRad⟩ := exists_acousticSpatialEnergy_fixedMoment_order_cost_bound ha hab hQmax hC a₀ e
  let e0 := Real.exp ((dRad:ℝ)*((b:ℝ)+2)^4)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt e0 (by norm_num : (1:ℝ)<2)
  let d₀ := dRad*(b+2)+k+dTrace
  let d := dTrace+(b+1)+d₀
  refine ⟨δ,d,hδ,?_⟩
  intro T a R P κ hT hR hP hα hTs hTR n hn c β f f' v F Jsource L Fjac J Y prev τ I Ic m ρ γ
    hρ A H D hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange hcM hOrigin hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ hMoment
    B W Γ E U X hB hΓ hBBase hΓBase hBLo hW hWBase hU hUBase hX hXBase hMass hPressureEq hRaw hInv 𝒟 w rhs
  obtain ⟨V,hV₀,hVRep,hEnergy,hWb,Z,hZ,hZRep,hZb⟩ := hTrace hT hR hP hα hTs hn J Y prev D
    hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange hcM hOrigin hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ B W Γ E U X hB hΓ hBBase hΓBase hBLo
    hW hWBase hU hUBase hX hXBase hMass hPressureEq hRaw hInv
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).2
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (weightedInverseSourceSobolevNorm_nonneg X m) hPrev) (norm_nonneg _)
  have hWn (s : Ic) : HasSpatialWeakDerivativesTo n (fun l => W l s) :=
    fun l x hl => hW s l x (by dsimp only [m]; omega)
  obtain ⟨⟨hF₀,hX₀,hS₀,hP₀'⟩,hFb,hXb,hSb,hPb⟩ :=
    hCost hT hR hP hα hTs hn W U X hWn (prev.sobolevSize n) hPrev hWb
  have he : P^e ≤ inverseStepFactor P n ^ e :=
    pow_le_pow_left₀ hP₀ (le_inverseStepFactor hP n) e
  rw [inverseStepFactor_pow] at he
  have heD := mul_le_mul_of_nonneg_right he hRhs
  have hRadial := hRad hT.le (zero_lt_one.trans_le hR) hTR ENNReal.toReal_nonneg hMoment hP hα hTs hRhs
    hF₀ hX₀ hS₀ hP₀' n (hFb.trans heD) (hXb.trans heD) (hSb.trans heD) (hPb.trans heD)
  have hExp : Real.exp ((dRad:ℝ)*((n:ℝ)+2)^4) ≤ P^k := by
    apply le_trans _ (hk.le.trans (pow_le_pow_left₀ zero_le_two hP _))
    apply Real.exp_le_exp.mpr
    have hn' : (n:ℝ) ≤ b := by exact_mod_cast hn.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hn']) _)
      (Nat.cast_nonneg _)
  have hRadBound : P^(dRad*(n+2))*Real.exp ((dRad:ℝ)*((n:ℝ)+2)^4) ≤ P^d₀ := calc
    _ ≤ P^(dRad*(b+2))*P^k := mul_le_mul (pow_le_pow_right₀ hP₁ (Nat.mul_le_mul_left _ (by omega)))
      hExp (Real.exp_nonneg _) (pow_nonneg hP₀ _)
    _ = P^(dRad*(b+2)+k) := (pow_add _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hP₁ (by dsimp only [d₀]; omega)
  let Q := P^d₀*rhs
  have hQ : 0 ≤ Q := mul_nonneg (pow_nonneg hP₀ _) hRhs
  have hME := hRadial.trans (mul_le_mul_of_nonneg_right hRadBound hRhs)
  have hTop : Q ≤ P^d*rhs := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hP₁ (by dsimp only [d]; omega)) hRhs
  have hPrevRhs : prev.sobolevSize n ≤ rhs := by
    have hs := weightedInverseSourceSobolevNorm_nonneg X m
    have hu := norm_nonneg (spatialSobolevTraceSize U m)
    dsimp only [rhs]
    linarith only [hs,hu]
  have hWQ : ‖spatialSobolevTraceSize W n‖ ≤ Q := hWb.trans (mul_le_mul
    (pow_le_pow_right₀ hP₁ (by dsimp only [d₀]; omega)) hPrevRhs hPrev (pow_nonneg hP₀ _))
  have hCom : (2:ℝ)^m*(Q+Q) ≤ P^(b+1)*Q := calc
    _ = (2:ℝ)^(m+1)*Q := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ zero_le_two hP _).trans (pow_le_pow_right₀ hP₁ (by dsimp only [m]; omega))) hQ
  have hGrow : 0 ≤ C*Real.exp (C*T*(2+3*Real.sqrt 3*((alo^2)⁻¹+3*ahi^2+1)*((n:ℝ)+1))^(4/3:ℝ)*
      ((eLpNorm Benv 4 (volume.restrict (Ioi 0))).toReal)^(4/3:ℝ)+
      C*T*((ahi+alo⁻¹+massEstimateConstant*(ahi+ahi^3))*(|a|/2)/R)) := mul_nonneg hC.le (Real.exp_nonneg _)
  have hEnergyBound := ENNReal.ofReal_le_ofReal (hME.trans hTop)
  rw [ENNReal.ofReal_mul hGrow] at hEnergyBound
  have hEnergy' := hEnergy.trans hEnergyBound
  refine ⟨V,hV₀,hVRep,hEnergy',Z,hZ,hZRep,hZb.trans ?_⟩
  calc
    _ ≤ P^dTrace*((2:ℝ)^m*(Q+Q)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hWQ hME) (by positivity)) (pow_nonneg hP₀ _)
    _ ≤ P^dTrace*(P^(b+1)*Q) := mul_le_mul_of_nonneg_left hCom (pow_nonneg hP₀ _)
    _ = P^d*rhs := by dsimp only [d,Q]; rw [pow_add P (dTrace+(b+1)) d₀,pow_add P dTrace (b+1)]; ring

end ChaplyginBlowup.Acoustic
