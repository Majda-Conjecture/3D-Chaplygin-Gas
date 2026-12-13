import ChaplyginBlowup.AcousticOriginalFixedDifferentiatedEnergy
import ChaplyginBlowup.AcousticFixedTraceConvention
import ChaplyginBlowup.AcousticOriginalTraceOrderReadout
import ChaplyginBlowup.AcousticFixedDensityCommutator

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
theorem PhysicalInverseSpatialReadout.exists_original_fixedAcousticTrace_bound_of_predecessor
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {alo ahi ν : ℝ} (ha : 0 < alo) (hab : alo ≤ ahi) (hν : 0 ≤ ν) (hsub : ν < 1)
    (b a₀ : ℕ) :
    ∃ (δ C : ℝ) (dFlux dExt dScalar dVelocity dPressure dρ dTrace : ℕ), 0 < δ ∧ 0 < C ∧
    ∀ {T a R P κ : ℝ} (hT : 0 < T), 1 ≤ R → 2 ≤ P → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n < b →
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
    let Cρ := P^dρ*(weightedInverseSourceSobolevNorm X n+prev.sobolevSize n)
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
      ‖spatialSobolevTraceSize W n‖ ≤ P^dTrace*prev.sobolevSize n ∧
      ∃ Z : List Space → Trace T EnergySpace,
        (∀ s, HasSpatialWeakDerivativesTo m (fun j => Z j s)) ∧
        (∀ s : Ic, (Y.energyTrace s : Space → AcousticFibre) =ᵐ[volume] fun x =>
          energyPairMap (((c (s,x))^2)⁻¹*(Z [] s x).fst,(Z [] s x).snd)) ∧
        ‖spatialSobolevTraceSize Z m‖ ≤ P^dTrace*((2:ℝ)^m*(‖spatialSobolevTraceSize W n‖+M*cost)) := by
  obtain ⟨δ,C,dFlux,dExt,dScalar,dVelocity,dPressure,hδ,hC,hEnergy⟩ :=
    exists_original_fixedAcousticSpatial_energy_with_explicit_growth basis ha hab hν hsub b a₀
  obtain ⟨dρ,hPressure⟩ := PhysicalInverseSpatialReadout.exists_fixedDensityBudget_from_original_source basis b a₀
  obtain ⟨dTrace,hTrace⟩ := exists_fixed_soundSquareTraceMultiplier_bound b a₀
  refine ⟨δ,C,dFlux,dExt,dScalar,dVelocity,dPressure,dρ,dTrace,hδ,hC,?_⟩
  intro T a R P κ hT hR hP hα hTs n hn c β f f' v F Jsource L Fjac J Y prev τ I Ic m ρ γ
    hρ A H D hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange hcM hOrigin hDensity hBounds hOdd Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄
    B W Γ E U X hB hΓ hBBase hΓBase hBLo hW hWBase hU hUBase hX hXBase hMass hPressureEq hRaw hInv 𝒟 w Cρ
    Cflux Rw Hext Cext Ccomm U₁ S V₀ Cpressure amp rate L4 M cost
  have hPpos : 0 < P := zero_lt_two.trans_le hP
  have hCpos (s : Ic) (x : Space) : 0 < c (s,x) := (inv_pos.mpr hPpos).trans_le (hRange s x).1
  have hBg : 1 ≤ weightedInverseBackgroundSobolevNorm (b+2) B Γ E := by
    unfold weightedInverseBackgroundSobolevNorm
    linarith only [norm_nonneg (spatialSobolevTraceSize B (b+4)),
      norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  have ha₀ : 1 ≤ a₀ := by
    by_contra! hz
    have hz' : a₀ = 0 := by omega
    have h3 : (3:ℝ) ≤ (3:ℝ)^(b+3) := by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : 1 ≤ b+3)
    have h := (h3.trans (le_mul_of_one_le_right (by positivity) hBg)).trans hBLo
    rw [hz',pow_zero] at h
    norm_num at h
  have hP₀ : P ≤ P^a₀ := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_two.trans hP) ha₀
  have hLower (s : Ic) (x : Space) : (P^a₀)⁻¹ ≤ c (s,x) :=
    (inv_anti₀ hPpos hP₀).trans (hRange s x).1
  have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).2
  have hDen₀ : 0 ≤ Cρ := mul_nonneg (pow_nonneg hPpos.le _)
    (add_nonneg (weightedInverseSourceSobolevNorm_nonneg X n) hPrev)
  have hDen (i : 𝒟) := hPressure hT hP hR hα hTs hn J Y prev hc.continuousOn hcS hvS hγS
    hRange B Γ E hB hΓ hBBase hΓBase hBLo X (fun l e hl => hX l e (by dsimp only [m]; omega))
    hXBase hPressureEq D hRaw hInv i
  have hWords (i : 𝒟) : (List.ofFn i).map axis = w i := by simp only [w,List.map_ofFn,Function.comp_def]
  simp only [hWords] at hDen
  obtain ⟨V,hV₀,hVrep,hVE,hVTop⟩ := hEnergy (a := a) hT hR hP hα hn Y D
    hc hv hρWord hcWord hvWord hγ hcS hvS hγS hRange hLower hcM hOrigin hDensity hBounds hOdd
    Benv b₀ hDt hDx hBM hMono hBpos hB₀ hEnv hB₄ B W Γ E U X hB hΓ hBBase hΓBase hBLo
    hW hWBase hU hUBase hX hXBase hMass hRaw hInv Cρ hDen₀ hDen
  have hTraceAt (j : ℕ) (hj : j ≤ b) {p : ℝ} (hp : p = 2 ∨ p = -2) :=
    hTrace hP c γ v hRange hcS hvS hγS B Γ E hB hΓ hBBase hΓBase hBLo (n := j) hj hp
  have hWn (s : Ic) : HasSpatialWeakDerivativesTo n (fun l => W l s) :=
    fun l e hl => hW s l e (by dsimp only [m]; omega)
  have hKRep := Y.kineticTrace_eq_soundPowerMultiplier (prev.acoustic [])
    (fun s x => (hCpos s x).le) prev.acoustic_rep
  have hK := (hTraceAt n hn.le (p := -2) (Or.inr rfl)).2.2 prev.acoustic W prev.acoustic_spatial hWn
    (by simpa only [hWBase] using hKRep)
  have hWBound := hK.trans (mul_le_mul_of_nonneg_left (prev.traceNorms_le_sobolevSize n).2 (pow_nonneg hPpos.le _))
  obtain ⟨hS,hSJ,hSbound⟩ := hTraceAt m (Nat.succ_le_of_lt hn) (p := 2) (Or.inl rfl)
  let P₀ := (energyPairMap.comp (inl ℝ ℝ Space)).comp (WithLp.fstL 2 ℝ ℝ Space)
  let A₁ (s : Ic) (x : Space) := ContinuousLinearMap.id ℝ AcousticFibre+((c (s,x))^(2:ℝ)-1) • P₀
  obtain ⟨Z,hZ,hZrep⟩ := exists_trace_spatialJets_of_finiteMultiplier A₁ hS hSJ W hW
  have hTopPos : 0 ≤ M*cost := (norm_nonneg (W (w (fun _ => 0)))).trans (hVTop _)
  have hWordSum : ‖spatialSobolevTraceSize W m‖ ≤ (2:ℝ)^m*(‖spatialSobolevTraceSize W n‖+M*cost) := by
    apply spatialSobolevTraceSize_le_of_wordBounds m W (add_nonneg (norm_nonneg _) hTopPos)
    intro k hk i
    by_cases hkn : k ≤ n
    · exact (norm_coordinate_traceWord_le_sobolevTraceSize W hkn i).trans (le_add_of_nonneg_right hTopPos)
    · have he : k = m := by dsimp only [m] at *; omega
      subst k
      rw [hWords]
      exact (hVTop i).trans (le_add_of_nonneg_left (norm_nonneg _))
  refine ⟨V,hV₀,hVrep,hVE,hWBound,Z,hZ,?_,(hSbound W Z hW hZ hZrep).trans
    (mul_le_mul_of_nonneg_left hWordSum (pow_nonneg hPpos.le _))⟩
  intro s
  filter_upwards [hZrep s] with x hx
  have hProd : Z [] s x = energyPairMap (c (s,x)^2*(W [] s x).fst,(W [] s x).snd) := by
    rw [hx]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change (W [] s x).fst+((c (s,x))^(2:ℝ)-1)*(W [] s x).fst = c (s,x)^2*(W [] s x).fst
      rw [Real.rpow_two]
      ring
    · change (W [] s x).snd+((c (s,x))^(2:ℝ)-1) • (0:Space) = (W [] s x).snd
      rw [smul_zero,add_zero]
  rw [← hWBase,hProd]
  change W [] s x = energyPairMap
    (((c (s,x))^2)⁻¹*(c (s,x)^2*(W [] s x).fst),(W [] s x).snd)
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (hCpos s x).ne'),one_mul]
  rfl

end ChaplyginBlowup.Acoustic
