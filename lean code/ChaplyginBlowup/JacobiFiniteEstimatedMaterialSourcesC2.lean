import ChaplyginBlowup.AcousticFiniteJacobiMaterialDecompositionC2
import ChaplyginBlowup.AcousticFinitePredecessorJacobiInputsC2
import ChaplyginBlowup.AcousticFinitePressurePolynomialBudget
import ChaplyginBlowup.FiniteJacobiRegularSourceBothOrders
import ChaplyginBlowup.FiniteJacobiValueBudget
import ChaplyginBlowup.FiniteJacobiRowDataC2
import ChaplyginBlowup.ClosedJacobiBesselCoefficientPaths
import ChaplyginBlowup.FiniteJacobiStaticClampedSlabC2
import ChaplyginBlowup.FiniteJacobiMaterialCoefficientSlab
import ChaplyginBlowup.FiniteJacobiPredecessorVelocityCoefficients
import ChaplyginBlowup.JacobiTwoSourceFiniteBudget
import ChaplyginBlowup.AcousticForceMassNorm
import ChaplyginBlowup.AcousticDriveClosedSlabBackground
import ChaplyginBlowup.AcousticBesselSlabCoefficientData
import ChaplyginBlowup.AcousticMassBalanceL2
import ChaplyginBlowup.WeightedInverseSameSolutionOutput
import ChaplyginBlowup.JacobiRadialForcing

/-! Finite physical double sources for the same acoustic and displacement
solution. The time values used for recovery are those of the actual
Bessel source with a zero left endpoint. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions NNReal InnerProductSpace RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational
local notation "L²c" => Sobolev.SpatialL2

set_option maxRecDepth 5200 in
set_option maxHeartbeats 27000000 in
theorem AcousticDriveSolution.exists_finiteEstimatedJacobiMaterialSourcesC2 {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ dFixed dTop : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → (Real.sqrt T)⁻¹ ≤ P^a₀ → ∀ {n : ℕ}, b ≤ n →
    ∀ {O : Set SpaceTime}, IsOpen O → Icc 0 T ×ˢ (univ : Set Space) ⊆ O →
    ∀ {c f f' : SpaceTime → ℝ} {v F K : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f' K),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let ρ (z : SpaceTime) := (c z)⁻¹
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let e := momentumResidual ρ v
    ContDiffOn ℝ 2 c O → ContDiffOn ℝ 2 v O →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => e (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => directional (1,0) v (t,x))) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => v (t,x)) →
    HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : I) x => directional (1,0) v (t,x)) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => e (t,x)) (cocompact Space) (𝓝 0)) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (max (n+3) (b+4)) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (max (n+2) (b+3)) (fun l => Γ l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => E l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian e (t,x))) →
    let B (k : ℕ) := weightedInverseBackgroundSobolevNorm k Bg Γ E
    (3:ℝ)^(b+3)*B (b+2) ≤ P^a₀ →
    ∀ {X : SpaceTime → Space} {β : SpaceTime → ℝ} {Gseed : MassSlabL2 T ρ}
      (J : OrdinaryJacobiSolution X v ρ β Gseed) (prev : PhysicalInverseSpatialReadout J Y n),
    ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo (n+1) src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let S := weightedInverseSourceSobolevNorm src
    prev.sobolevSize b ≤ P^a₀*S b →
    let Hraw (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => ρ (t,x)) Hraw Y.source →
    let rhs := S (n+1)+prev.sobolevSize n+B (n+1)*S b
    let θ := ((n:ℝ)+2)^3*Real.log ((n:ℝ)+3)
    let Z (d : ℕ) := P^(d*(n+2))*Real.exp ((d:ℝ)*θ)
    let χ := conjugatingWeight a R
    MemLp (fun z : SpaceTime => χ z.2 • F z) 2 (slabVolume T) →
    ∀ (Gweight : MassSlabL2 T ρ),
    (Gweight : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] (fun z =>
      χ z.2 • F z+weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) →
    WeakBalanceOn (Ioo 0 T) Y.state.p (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c f J.velocity z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) →
    ∀ L : ℝ≥0, (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ L) →
    (∀ t ∈ Ioo 0 T, ∀ x, ‖v (t,x)‖ ≤ L ∧ |γ (t,x)| ≤ L ∧ ‖spatialGradient c (t,x)‖ ≤ L) →
    ∃ (G₀ G₁ : MassSlabL2 T ρ) (U : List Space → spaceFirstL2 T) (V₁ : List Space → Trace T SpatialL2),
      (∀ φ : 𝓓(slabInterior T,Space),
        (∫ y, ⟪G₁ y,materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y⟫ ∂slabVolume T)+
        (∫ y, ⟪(Gweight-G₀ : MassSlabL2 T ρ) y,φ y⟫ ∂slabVolume T) = 0) ∧
      HasSpatialWeakDerivativesTo (n+1) U ∧ (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => V₁ l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U []) t x = G₀ (t,x)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (V₁ []) t x = G₁ (t,x)) ∧
      V₁ [] (leftEndpoint hT.le) = 0 ∧
      ‖spatialSobolevTraceSize V₁ b‖ ≤ P^dFixed*S b ∧ ‖spatialSobolevTraceSize V₁ (n+1)‖ ≤ Z dTop*rhs ∧
      labelTimeSobolevNorm U b+Real.sqrt T*‖spatialSobolevTraceSize V₁ b‖ ≤ P^dFixed*S b ∧
      labelTimeSobolevNorm U (n+1)+Real.sqrt T*‖spatialSobolevTraceSize V₁ (n+1)‖ ≤ Z dTop*rhs := by
  let cost (j : ℕ) := ((j:ℝ)+2)^3*Real.log ((j:ℝ)+3)
  have hCost (j : ℕ) : ((j:ℝ)+2)^3 ≤ cost j := by
    have hLog : 1 ≤ Real.log ((j:ℝ)+3) := (Real.le_log_iff_exp_le (by positivity)).mpr
      (Real.exp_one_lt_three.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg j)))
    exact le_mul_of_one_le_right (by positivity) hLog
  have hCost₀ (j : ℕ) : 0 ≤ cost j := (by positivity : 0 ≤ ((j:ℝ)+2)^3).trans (hCost j)
  obtain ⟨dV,hVelocity⟩ := exists_finite_predecessorVelocityCoefficients_of_closedSlices b a₀
  obtain ⟨dS₀,dS₁,hStatic⟩ := exists_finite_jacobiStaticCoefficient_clampedSlabC2 basis b a₀
  obtain ⟨dM₀,dM₁,hMaterial⟩ := exists_finite_regularJacobiMaterialCoefficient_slab_contDiffTwo b a₀ hb
  obtain ⟨dI₀,dI₁,hInputs⟩ := AcousticDriveSolution.exists_finitePredecessorJacobiInputsC2 basis b a₀ hb 3 (by decide)
  obtain ⟨dP₁,dP₀,hPress⟩ :=
    AcousticDriveSolution.exists_finitePressureGradient_bound_from_polynomial_background_slices basis b (a₀+1) (by omega)
  obtain ⟨C,K,hC,hK,hValue⟩ := exists_finiteJacobiBesselValue_trace_twoOrders_of_background_slices basis
  let ell := (b+2)^2+1
  let k := a₀+dV+dS₀+dS₁+dM₀+dM₁+dI₀+dI₁+dP₀+dP₁+ell+3
  obtain ⟨df,dh,hRegular⟩ :=
    AcousticFinitePressureSpatialData.exists_jacobiRegular_realSobolev_twoOrders b k hb cost hCost₀
  obtain ⟨ef,eh,hValueBudget⟩ := finiteJacobiValue_budget b k C K hC hK cost hCost
  refine ⟨df+ef+a₀+1,dh+eh+a₀+1,?_⟩
  intro T P a R hT hP hR ha hTs hTinv n hbn O hO hSlab c f f' v F Kdrive Y I τ ρ γ e hc hv hcS hvS hγx heS hvtS hVpath hVtpath hRange hDecay
    Bg Γ E hBg hΓ hE hBg₀ hΓ₀ hE₀ B hFixed X β Gseed J prev src hSrc hSource S hBase Hraw hPressure
    rhs θ Z χ hExternal Gweight hGw hBal L htL hxL
  let interior := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hInt : IsOpen interior := isOpen_Ioo.prod isOpen_univ
  have hInto : interior ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hPpos := zero_lt_two.trans_le hP
  have hPositive (t : I) (x : Space) := (inv_pos.mpr hPpos).trans_le (hRange t x).1
  have hDiv : ContinuousOn (spatialDivergence v) O := by
    change ContinuousOn (fun z => ∑ i : Fin 3, (velocityJacobian v z) (axis i) i) O
    refine continuousOn_finsetSum _ fun i _ => ?_
    let p := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (axis i))
    exact p.continuous.comp_continuousOn (velocityJacobian_contDiffOn_one_of_two hO hv).continuousOn
  have hDc : ContinuousOn (materialDerivative v c) O :=
    ((hc.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply
      (contDiffOn_const.prodMk (hv.of_le (by norm_num)))).continuousOn
  have hγClosed : ContinuousOn γ (I ×ˢ (univ : Set Space)) :=
    (hDiv.mono hSlab).sub ((hDc.mono hSlab).div (hc.continuousOn.mono hSlab)
      (fun z hz => (hPositive ⟨z.1,hz.1⟩ z.2).ne'))
  let v' := v ∘ clampTime hT.le
  have hV (t : ℝ) (ht : t ∈ I) (x : Space) : v' (t,x) = v (t,x) :=
    congrArg v (clampTime_eq_of_mem hT.le (z := (t,x)) ht)
  have hSl (t : ℝ) (ht : t ∈ I) : (fun x => v' (t,x)) = fun x => v (t,x) := funext (hV t ht)
  let Ya := Y.congr_background_on_openSlab (c' := c) (v' := v') (fun _ _ _ => rfl)
    (fun t ht x => (hV t (Ioo_subset_Icc_self ht) x).symm)
  have hState : Ya.state = Y.state := rfl
  have hSrcY : Ya.source = Y.source := rfl
  let γ' (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c z/c z
  have hγId (t : ℝ) (ht : t ∈ I) (x : Space) : γ' (t,x) = γ (t,x) := by
    simp only [γ',γ,spatialDivergence,materialDerivative,hV t ht]
  have hγOpen : ContinuousOn γ' interior :=
    (hγClosed.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ))).congr
      (fun z hz => hγId z.1 (Ioo_subset_Icc_self hz.1) z.2)
  have hvClosed : ContDiffOn ℝ 2 v' (I ×ˢ (univ : Set Space)) :=
    (hv.mono hSlab).congr (fun z hz => hV z.1 hz.1 z.2)
  have hvOpen : ContinuousOn v' interior := hvClosed.continuousOn.mono
    (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ))
  obtain ⟨hLip,hC,hInv,hvLp,hγLp,hct,hcx,hFlux⟩ :=
    Ya.bessel_physical_slab_bounds_contDiffOne hT hPpos hO hSlab (hc.of_le (by norm_num)) hvOpen hγOpen hRange L htL
      (fun t ht x => by
        change ‖v' (t,x)‖ ≤ (L:ℝ) ∧ |γ' (t,x)| ≤ (L:ℝ) ∧ ‖spatialGradient c (t,x)‖ ≤ (L:ℝ)
        rw [hV t (Ioo_subset_Icc_self ht),hγId t (Ioo_subset_Icc_self ht)]
        exact hxL t ht x)
  let vol := (volume : Measure Space)
  let ν := τ.prod vol
  let Vr (t : ℝ) (i : Fin 3) (x : Space) := (v' (t,x) i : ℂ)
  let fJ (i : Fin 3) (j : Bool × Fin 3) := jacobiBesselValueCoefficient a R v' i j
  let row (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) := (fJ i j (t,x):ℂ)
  let rowt (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
    Complex.ofReal (directional (1,0) (fJ i j) (t,x))
  let rowD (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
    rowt i j t x + ∑ k : Fin 3, Sobolev.partialCoeff (axis k) (row i j t) x * Vr t k x
  obtain ⟨_,hVs,Vb,Vjets,hVb,hVm,hVsup,hVjets⟩ :=
    hVelocity hT hP hbn c v (hv.continuousOn.mono hSlab) hcS hvS Bg Γ E
      (fun t l e hl => hBg t l e (lt_of_lt_of_le hl (by omega))) hBg₀ hFixed
  obtain ⟨hCs,hCm,sC,Cjets,hCcap,hCjets⟩ :=
    hStatic hT hP hR ha hbn c γ v hRange (hv.mono hSlab) hvS hcS hγx Bg Γ E
      (fun t l e hl => hBg t l e (lt_of_lt_of_le hl (le_max_left _ _))) (fun t l e hl => hΓ t l e (lt_of_lt_of_le hl (le_max_left _ _))) hBg₀ hΓ₀ hFixed
  obtain ⟨hGsm,sG,hGcap,hGm,hGrow⟩ :=
    exists_jacobiRegularLogGradient_timeData hT a (zero_lt_one.trans_le hR)
  obtain ⟨_,hDis,sD,Djets,_,hDcap,hDm,hDjets⟩ :=
    hMaterial hT hP hR ha hbn hO hSlab c v hc hv hcS hvS heS hDecay Bg Γ E
      (fun t l e hl => hBg t l e (lt_of_lt_of_le hl (le_max_left _ _))) hE hBg₀ hE₀ hFixed
  have hVcap (t : ℝ) (i : Fin 3) (j : ℕ) (hj : j ≤ 3) (x : Space) :=
    hVb t i j (hj.trans (by omega : 3 ≤ n)) x
  let hvcoeff (t : ℝ) : Sobolev.BoundedBesselCoefficientWords (Vr t) :=
    Sobolev.finiteBesselCoefficientWords (hVs t) Vb (hVcap t)
  have hVprod (l : List (Fin 3)) (hl : l.length ≤ 3) (i : Fin 3) :
      MemLp (fun z : SpaceTime => Sobolev.spatialCoefficientJet l (Vr z.1 i) z.2) ⊤ ν := by
    simpa only [Sobolev.spatialCoefficientJet_eq_reverse_ordered,Vr,v',Function.comp_apply,clampTime,ν,vol]
      using hVsup i (l.reverse.map axis) (by simp only [List.length_map,List.length_reverse]; omega)
  let cap (i : Fin 3) (j : Bool × Fin 3) (l : List Space) :=
    if j.1 then sC i j.2 l else sG i l
  have hRowS (t : ℝ) (i : Fin 3) (j : Bool × Fin 3) : ContDiff ℝ ∞ (row i j t) := by
    obtain ⟨flag,j⟩ := j
    cases flag
    · exact (hGsm t i).1
    · exact hCs t i j
  have hRowM (i : Fin 3) (j : Bool × Fin 3) : AEStronglyMeasurable (Function.uncurry (row i j)) ν := by
    obtain ⟨flag,j⟩ := j
    cases flag
    · exact hGm i []
    · exact hCm i j []
  have hRowC (t : ℝ) (i : Fin 3) (j : Bool × Fin 3) (l : List Space)
      (hl : l.length ≤ 1) (x : Space) : ‖orderedDerivative l (row i j t) x‖ ≤ cap i j l := by
    obtain ⟨flag,j⟩ := j
    cases flag
    · exact hGcap t i l x
    · exact hCcap i j l (by omega) t x
  have hVr (t : ℝ) (j : Fin 3) (x : Space) : ‖Vr t j x‖ ≤ Vb j 0 := by
    simpa only [norm_iteratedFDeriv_zero,Vr,v',Function.comp_apply,clampTime] using hVcap t j 0 (by decide) x
  obtain ⟨hRow,hRowSup,hRowD,cb,A₀,A₁,hcb,hA₀,hA₁,hA,hAt⟩ :=
    finiteJacobiRowData_of_spatialCapsC2 (a := a) hT (zero_lt_one.trans_le hR) v (hv.mono hSlab)
      (fun t i => hvcoeff t i [] (by decide)) (fun i => Vb i 0) hVr hRowS hRowM cap (fun i j => sD i j [])
      hRowC (fun t i j => (hDis i j t).2)
      (fun t i j x => hDcap i j [] (by simp only [List.length_nil]; omega) t x)
      (fun i j => hDm i j [])
  let vPart (t : ℝ) (i : Fin 3) := hvcoeff t i [i] (by simp)
  let Cj (t : ℝ) (i j : Fin 3) := row i (true,j) t
  let DC (t : ℝ) (i j : Fin 3) := rowD i (true,j) t
  let g (t : ℝ) (i : Fin 3) := row i (false,0) t
  let Dg (t : ℝ) (i : Fin 3) := rowD i (false,0) t
  let hCj (t : ℝ) (i j : Fin 3) := (hRow i (true,j) t).1
  let hDC (t : ℝ) (i j : Fin 3) := (hRow i (true,j) t).2.2.2
  let hg (t : ℝ) (i : Fin 3) := (hRow i (false,0) t).1
  let hDg (t : ℝ) (i : Fin 3) := (hRow i (false,0) t).2.2.2
  have hClosedTime : ∀ᵐ z ∂slabVolume T, z.1 ∈ I := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Space)))] with z hz
    exact Ioo_subset_Icc_self hz.1
  have hRho : ∀ᵐ z ∂slabVolume T, ρ z ∈ Icc P⁻¹ P := by
    filter_upwards [hClosedTime] with z hz
    let t : I := ⟨z.1,hz⟩
    have h := hRange t z.2
    refine ⟨(inv_le_inv₀ hPpos (hPositive t z.2)).2 h.2,?_⟩
    simpa only [inv_inv] using (inv_le_inv₀ (hPositive t z.2) (inv_pos.mpr hPpos)).2 h.1
  have hUpper := slabMassMeasure_le_smul_volume (hRho.mono fun _ hz => hz.2)
  have hLower : slabVolume T ≤ ENNReal.ofReal P • slabMassMeasure T ρ := by
    simpa only [inv_inv] using slabVolume_le_massMeasure (inv_pos.mpr hPpos) (hRho.mono fun _ hz => hz.1)
  have absMass := Measure.absolutelyContinuous_of_le_smul hUpper
  have absVolume := Measure.absolutelyContinuous_of_le_smul hLower
  let Fω (z : SpaceTime) := χ z.2 • F z
  have hFmass : MemLp Fω 2 (slabMassMeasure T ρ) := (hExternal.smul_measure ENNReal.ofReal_ne_top).mono_measure hUpper
  let Fmass : MassSlabL2 T ρ := hFmass.toLp Fω
  have hFr : (Fmass : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] Fω := hFmass.coeFn_toLp
  have hFv := absVolume.ae_le hFr
  rw [slabVolume_eq_prod] at hFv
  have hActual : (Gweight : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] fun z =>
      Fmass z+weightedPressureOperator a R c v' z (Ya.state.p z,Ya.state.q z) := by
    filter_upwards [hGw,hFr,absMass.ae_le hClosedTime] with z hz hF ht
    rw [hState,hF,hz]
    simp only [Fω,weightedPressureOperator,velocitySkew,velocityJacobian,hV z.1 ht]
  obtain ⟨Cpath,Dpath,Bpath,hCpath,hDpath,hCpathRep,hDpathRep,hPathRate⟩ :=
    exists_jacobiBesselRows_closedPaths_of_timeDerivative (a := a) hT (zero_lt_one.trans_le hR)
      hO hSlab v hv hvS hvtS hVpath hVtpath
  have hRowC1 (i : Fin 3) (j : Bool × Fin 3) :
      ContDiffOn ℝ 1 (jacobiBesselValueCoefficient a R v' i j) interior :=
    (jacobiBesselValueCoefficient_contDiffOn_one (uniqueDiffOn_Icc hT) hvClosed a
      (zero_lt_one.trans_le hR) i j).mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hDec := Ya.exists_finiteWeightedJacobiMaterialDecompositionC2 (a := a) (zero_lt_one.trans_le hR)
    hvClosed ((hc.mono hInto).of_le (by norm_num)) (fun t ht x => (hPositive ⟨t,Ioo_subset_Icc_self ht⟩ x).ne')
    (fun t ht x => by rw [abs_of_pos (hPositive ⟨t,ht⟩ x)]; exact (hRange ⟨t,ht⟩ x).2)
    (fun t ht => (hcS ⟨t,ht⟩).continuous) hLip
    hPpos.le hPpos.le hLower hUpper Fmass Gweight hActual hC hInv hvLp hγLp hct hcx hFlux hVs Vb hVcap hVprod
    hCj (fun t i j => (hRow i (true,j) t).2.2.1) hDC hg (fun t i => (hRow i (false,0) t).2.2.1) hDg
    (fun t i j k => (hRow i (true,j) t).2.1 k) (fun t i k => (hRow i (false,0) t).2.1 k)
    (fun t i j => hRowS t i (true,j)) (fun t i => hRowS t i (false,0))
    (fun i j => cb i (true,j)) (fun i => cb i (false,0))
    (fun t i j => hcb i (true,j) t) (fun t i => hcb i (false,0) t)
    (fun i j => hRowSup i (true,j)) (fun i => hRowSup i (false,0))
    Cpath Dpath Bpath hCpath hDpath hCpathRep hDpathRep hPathRate hRowC1
  obtain ⟨G₀,G₁,W₀,W₁,S₀,S₁,_,hS₀,hS₁,hG₀,hG₁,_,_,hWeak,
    Z₀,P₀,Breal,Q₀,J₀,F₀,r,H,hZ,hPow,hQ,hBs,hJ,hF,hr,hH,hVal,hForm⟩ := hDec
  let M := complexifySpatialL2.compLpL 2 τ
  let Bsrc (z : SpaceTime) := c z*(Ya.source.p z+2*γ' z*Ya.state.p z)+timePartial c z*Ya.state.p z-
    ⟪spatialGradient c z,vectorFlux (c z) (v' z) (Ya.state.q z) (Ya.state.p z)⟫_ℝ
  have hBrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, M Breal t x = (Bsrc (t,x):ℂ) := by
    filter_upwards [complexifySpatialL2.coeFn_compLpL Breal,hBs] with t hM hb
    change M Breal t = complexifySpatialL2 (Breal t) at hM
    rw [hM]
    exact complexifySpatialL2_of_rep hb
  have hFrep (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, F₀ i t x = (Fω (t,x) i:ℂ) := by
    filter_upwards [hF i,Measure.ae_ae_eq_curry_of_prod hFv] with t ht htF
    filter_upwards [ht,htF] with x hx he
    exact hx.symm.trans (congrArg (fun w : Space => (w i : ℂ)) he)
  have hvSlice' (t : I) : ContDiff ℝ ∞ (fun x => v' (t,x)) := (hSl t t.property).symm ▸ hvS t
  have hγSlice' (t : I) : ContDiff ℝ ∞ (fun x => γ' (t,x)) :=
    (funext (hγId t t.property)).symm ▸ hγx t
  have hBg₀' (t : I) : (Bg [] t : Space → AcousticFibre) =ᵐ[vol] fun x => energyPairMap (c (t,x)-1,v' (t,x)) :=
    (hBg₀ t).mono fun x hx => by simpa only [hV t t.property] using hx
  have hΓ₀' (t : I) : (Γ [] t : Space → ℝ) =ᵐ[vol] fun x => γ' (t,x) :=
    (hΓ₀ t).mono fun x hx => hx.trans (hγId t t.property x).symm
  let drive (z : SpaceTime) := weightedScalarBase a R c f J.velocity z+
    weightedScalarOperator a R c γ' v' z (Ya.state.p z,Ya.state.q z)
  have hBal' : WeakBalanceOn (Ioo 0 T) Ya.state.p
      (fun z => vectorFlux (c z) (v' z) (Ya.state.q z) (Ya.state.p z)) drive := by
    apply hBal.congr_time (fun _ _ => rfl)
    · intro z hz
      simp only [hState,hV z.1 (Ioo_subset_Icc_self hz)]
    · intro z hz
      simp only [drive,hState,hγId z.1 (Ioo_subset_Icc_self hz),weightedScalarOperator,
        hV z.1 (Ioo_subset_Icc_self hz)]
  obtain ⟨hMassSource,hDrive⟩ := Ya.weightedMassSources_memLp_of_balance (a := a) (R := R)
    (u := J.velocity) (f := f) hγOpen hγSlice' Γ (fun t l e hl => hΓ t l e (lt_of_lt_of_le hl (by omega))) hΓ₀' hBal'
  have hN (j : ℕ) : ‖coupledSobolevTraceSize j prev.velocity prev.acoustic‖ ≤ prev.sobolevSize j := by
    unfold PhysicalInverseSpatialReadout.sobolevSize weightedInversePhysicalSobolevNorm
    exact (le_add_of_nonneg_right (labelTimeSobolevNorm_nonneg _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le hT.le) (Real.exp_pos _).le)
        (labelTimeSobolevNorm_nonneg _ _)))
  have hUrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, traceExtension hT.le (prev.velocity []) t x = J.velocity (t,x) := by
    filter_upwards [traceToLp_ae hT.le (prev.velocity []),prev.velocity_ae] with t heq hRaw
    simpa only [← heq] using hRaw
  have hP₁ := one_le_two.trans hP
  have hBg₁ : (3:ℝ)^(b+2)*B (b+2) ≤ P^a₀ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
      (by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity)).trans hFixed
  obtain ⟨Zs,Ps,Rs,Qs,Fs,hZ₀,hP₀,hR₀,hQ₀,hF₀,hZs,hPs,hRs,hQs,hFs,hFbound,hIlow,hIhigh,
    Wval,hWval,hWinit,hWz,hWq,hWlo,hWhi⟩ :=
    hInputs (f := f) (F := F) (u := J.velocity) hT hP hR ha hTs hbn Ya hRange (hc.mono hInto) hvOpen hγOpen hcS hvSlice' hγSlice'
      Bg Γ E hBg hΓ hBg₀' hΓ₀' hBg₁ prev.velocity prev.acoustic src
      prev.velocity_spatial prev.acoustic_spatial hSrc hUrep prev.acoustic_rep hSource ((hN b).trans hBase)
      Z₀ P₀ Q₀ F₀ (M Breal) r vPart (hZ.mono fun _ ht => ht.symm) (hPow.mono fun _ ht => ht.symm)
      (fun i => (hQ i).mono fun _ ht => ht.symm) hFrep hBrep hr hMassSource hDrive hBal'
  have hPow {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP₁ h
  have hPa : P^a₀ ≤ P^(a₀+1) := hPow (Nat.le_succ a₀)
  have hPmajor : P ≤ P^(a₀+1) := by
    simpa only [pow_one] using hPow (show 1 ≤ a₀+1 by omega)
  have hRangeP (t : I) (x : Space) : c (t,x) ∈ Icc (P^(a₀+1))⁻¹ (P^(a₀+1)) :=
    ⟨((inv_le_inv₀ (pow_pos hPpos _) hPpos).2 hPmajor).trans (hRange t x).1,
      (hRange t x).2.trans hPmajor⟩
  obtain ⟨_,_,_,Yp,_,hPressLow,hPressTop⟩ := hPress (f := f) (F := F) (γ := γ) (u := J.velocity)
    hT hR hP ha (hTs.trans hPa) hbn Y hRangeP (hc.continuousOn.mono hSlab) hcS hvS hγx Bg Γ E
    hBg hΓ hBg₀ hΓ₀ (hFixed.trans hPa) prev.velocity prev.acoustic src prev.rate prev.displacement
    prev.velocity_spatial prev.acoustic_spatial prev.velocity_ae prev.acoustic_rep
    (hSrc.mono (Nat.le_succ n)) hSource
    (hBase.trans (mul_le_mul_of_nonneg_right hPa (weightedInverseSourceSobolevNorm_nonneg _ _))) hPressure
  have hHnorm (j : ℕ) : 0 ≤ B j := by dsimp only [B,weightedInverseBackgroundSobolevNorm]; positivity
  have hSpos (j : ℕ) : 0 ≤ S j := weightedInverseSourceSobolevNorm_nonneg _ _
  have hPrev : 0 ≤ prev.sobolevSize n :=
    weightedInversePhysicalSobolevNorm_nonneg hT.le n prev.velocity prev.acoustic prev.rate prev.displacement
  have hRhs : 0 ≤ rhs := add_nonneg (add_nonneg (hSpos _) hPrev) (mul_nonneg (hHnorm _) (hSpos _))
  have hOff : B (n+1)*S b ≤ rhs := le_add_of_nonneg_left (add_nonneg (hSpos _) hPrev)
  have hSle (j : ℕ) (hj : j ≤ n+1) : S j ≤ S (n+1) := weightedInverseSourceSobolevNorm_monotone src hj
  let growth (d : ℕ) := P^(d*(n+2))*Real.exp ((d:ℝ)*((n:ℝ)+2)^3)
  let z := P^(n+2)*Real.exp θ
  have hZpow (d : ℕ) : Z d = z^d := by
    dsimp only [Z,z]
    rw [mul_pow,← pow_mul,← Real.exp_nat_mul,Nat.mul_comm (n+2) d]
  have hθ₀ : 0 ≤ θ := hCost₀ n
  have hZ₀' (d : ℕ) : 0 ≤ Z d := mul_nonneg (pow_nonneg hPpos.le _) (Real.exp_pos _).le
  have hZmono {i j : ℕ} (hij : i ≤ j) : Z i ≤ Z j := by
    have hZ₁ : 1 ≤ z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁) (Real.one_le_exp hθ₀)
    rw [hZpow,hZpow]
    exact pow_le_pow_right₀ hZ₁ hij
  have hGcost (d : ℕ) : growth d ≤ Z d :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hCost n) (Nat.cast_nonneg d))) (by positivity)
  have hPZ (d : ℕ) : P^d ≤ Z d :=
    (pow_le_pow_right₀ hP₁ (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (show 1 ≤ n+2 by omega))).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have hZproduct (i j : ℕ) : Z i*Z j = Z (i+j) := by rw [hZpow,hZpow,hZpow,pow_add]
  let inputBudget := S (n+1)+‖coupledSobolevTraceSize n prev.velocity prev.acoustic‖+B (n+1)*S b
  have hInputBudget : inputBudget ≤ rhs := add_le_add (add_le_add le_rfl (hN n)) le_rfl
  have hInputNonneg : 0 ≤ inputBudget :=
    add_nonneg (add_nonneg (hSpos (n+1)) (norm_nonneg _)) (mul_nonneg (hHnorm (n+1)) (hSpos b))
  have hInputGrowth : growth dI₁*inputBudget ≤ Z dI₁*rhs :=
    mul_le_mul (hGcost dI₁) hInputBudget hInputNonneg (hZ₀' dI₁)
  have hI_low (l : List (Fin 3)) (hl : l.length ≤ b) :=
    hIlow l hl
  have hI_high (l : List (Fin 3)) (hl : l.length ≤ n) :=
    hIhigh l hl
  let U₀ := P^dI₀*S b
  let U₁ := Z dI₁*rhs
  have hUpos : 0 ≤ U₀ := mul_nonneg (pow_nonneg hPpos.le _) (hSpos _)
  have hUtop : 0 ≤ U₁ := mul_nonneg (hZ₀' _) hRhs
  have hIco (i : Fin 3) (l : List (Fin 3)) (hl : l.length ≤ b) :
      ‖Zs (l.map axis)‖ ≤ U₀ ∧ ‖Qs i (l.map axis)‖ ≤ U₀ :=
    ⟨(hI_low l hl).1,(hI_low l hl).2.2.2 i⟩
  have hIco' (i : Fin 3) (l : List (Fin 3)) (hl : l.length ≤ n) :
      ‖Zs (l.map axis)‖ ≤ U₁ ∧ ‖Qs i (l.map axis)‖ ≤ U₁ := by
    exact ⟨(hI_high l hl).1.trans hInputGrowth,((hI_high l hl).2.2.2 i).trans hInputGrowth⟩
  have hIrest (l : List (Fin 3)) (hl : l.length ≤ b) :
      ‖Rs (l.map axis)‖ ≤ U₀ ∧ ‖Ps (l.map axis)‖ ≤ U₀ :=
    ⟨(hI_low l hl).2.2.1,(hI_low l hl).2.1⟩
  have hIrest' (l : List (Fin 3)) (hl : l.length ≤ n) :
      ‖Rs (l.map axis)‖ ≤ U₁ ∧ ‖Ps (l.map axis)‖ ≤ U₁ := by
    exact ⟨(hI_high l hl).2.2.1.trans hInputGrowth,(hI_high l hl).2.1.trans hInputGrowth⟩
  have hMom (i : Fin 3) : ∀ᵐ t ∂τ, H i t = M (J₀ i) t-
      ∑ j, Sobolev.scalarCoefficientL2 (hvcoeff t j [i] (by simp)) (Qs j [] t) := by
    simpa only [hQ₀] using hH i
  have hReg (i : Fin 3) : ∀ᵐ t ∂τ, W₀ i t =
      Sobolev.finiteJacobiRegularSourceL2 (hvcoeff t) (hCj t) (hDC t) (hg t) (hDg t)
        (Zs [] t) (Rs [] t) (Ps [] t) (fun j => Qs j [] t) (fun j => Fs j [] t) (fun j => H j t) i := by
    simpa only [hZ₀,hR₀,hP₀,hQ₀,hF₀] using hForm i
  let A (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) (t : ℝ) : Space → ℂ :=
    match j with
    | .inl (false,k) => Cj t i k
    | .inl (true,k) => DC t i k
    | .inr _ => Dg t i
  let Ai (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) (t : ℝ) : List Space → L²c :=
    match j with
    | .inl (false,k) => Cjets i k t
    | .inl (true,k) => Djets i (true,k) t
    | .inr _ => Djets i (false,0) t
  have hAdiff (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (A i j t) := by
    rcases j with ⟨flag,j⟩ | ⟨⟩
    · cases flag
      · exact Eventually.of_forall fun t => hCs t i j
      · filter_upwards [hRowD i (true,j)] with t ht
        change rowD i (true,j) t = _ at ht
        change ContDiff ℝ ∞ (rowD i (true,j) t)
        rw [ht]
        exact (hDis i (true,j) t).1
    · filter_upwards [hRowD i (false,0)] with t ht
      change rowD i (false,0) t = _ at ht
      change ContDiff ℝ ∞ (rowD i (false,0) t)
      rw [ht]
      exact (hDis i (false,0) t).1
  have hAm (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) (l : List Space) :
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2) ν := by
    have hChange (k : Bool × Fin 3) :
        AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (rowD i k z.1) z.2) ν :=
      (hDm i k l).congr ((Measure.quasiMeasurePreserving_fst.ae (hRowD i k)).mono
        fun z hz => congrArg (fun f : Space → ℂ => orderedDerivative l f z.2) hz.symm)
    rcases j with ⟨flag,j⟩ | ⟨⟩
    · cases flag
      · exact hCm i j l
      · exact hChange (true,j)
    · exact hChange (false,0)
  have hAp (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) (l : List Space) (hl : l.length ≤ n+1-2) :
      MemLp (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2) ⊤ ν := by
    have hChange (k : Bool × Fin 3) :
        ∀ᵐ z ∂ν, ‖orderedDerivative l (rowD i k z.1) z.2‖ ≤ sD i k l := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hRowD i k)] with z hz
      change rowD i k z.1 = _ at hz
      rw [hz]
      exact hDcap i k l (by omega) z.1 z.2
    rcases j with ⟨flag,j⟩ | ⟨⟩
    · cases flag
      · exact memLp_top_of_bound (hAm i (.inl (false,j)) l) (sC i j l)
          (Eventually.of_forall fun z => hCcap i j l (by omega) z.1 z.2)
      · exact memLp_top_of_bound (hAm i (.inl (true,j)) l) (sD i (true,j) l) (hChange (true,j))
    · exact memLp_top_of_bound (hAm i (.inr ()) l) (sD i (false,0) l) (hChange (false,0))
  let D₀ := P^k
  let D₁ := Z k*B (n+1)
  have hAi (i : Fin 3) (j : (Bool × Fin 3) ⊕ Unit) : ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n+1 → (Ai i j t l : Space → ℂ) =ᵐ[vol] orderedDerivative l (A i j t)) ∧
      HasSpatialWeakDerivativesTo (n+1) (Ai i j t) ∧
      (∀ l ≤ b+1, spatialWordMaximum (Ai i j t) l ≤ D₀) ∧
      (∀ l ≤ n+1, spatialWordMaximum (Ai i j t) l ≤ D₁) := by
    have hLo {d : ℕ} (hd : d ≤ k) : P^d ≤ D₀ := hPow hd
    have hHi {d : ℕ} (hd : d ≤ k) : growth d*B (n+1) ≤ D₁ :=
      mul_le_mul_of_nonneg_right ((hGcost d).trans (hZmono hd)) (hHnorm _)
    have hD (j : Bool × Fin 3) := (hDjets i j).and (hRowD i j)
    rcases j with ⟨flag,j⟩ | ⟨⟩
    · cases flag
      · exact Eventually.of_forall fun t => ⟨(hCjets i j t).1,(hCjets i j t).2.1,
          fun l hl => ((hCjets i j t).2.2.1 l hl).trans (hLo (by dsimp only [k]; omega)),
          fun l hl => ((hCjets i j t).2.2.2 l hl).trans (hHi (by dsimp only [k]; omega))⟩
      · apply (hD (true,j)).mono
        rintro t ⟨h,he⟩
        exact ⟨fun l hl => (h.1 l hl).trans (Eventually.of_forall fun x =>
          (congrArg (fun f : Space → ℂ => orderedDerivative l f x) he).symm),
          h.2.1,fun l hl => (h.2.2.1 l hl).trans (hLo (by dsimp only [k]; omega)),
          fun l hl => (h.2.2.2 l hl).trans (hHi (by dsimp only [k]; omega))⟩
    · apply (hD (false,0)).mono
      rintro t ⟨h,he⟩
      exact ⟨fun l hl => (h.1 l hl).trans (Eventually.of_forall fun x =>
        (congrArg (fun f : Space → ℂ => orderedDerivative l f x) he).symm),
        h.2.1,fun l hl => (h.2.2.1 l hl).trans (hLo (by dsimp only [k]; omega)),
        fun l hl => (h.2.2.2 l hl).trans (hHi (by dsimp only [k]; omega))⟩
  have hRinv : max 1 R⁻¹ = 1 :=
    max_eq_left ((inv_le_one₀ (zero_lt_one.trans_le hR)).2 hR)
  have hLogcap (d : ℕ) := fun i l hl => hGrow i d l hl
  let W (d : ℕ) := |a| * (2:ℝ)^((d+1)^2)
  have hWcap (d : ℕ) (i : Fin 3) (l : List (Fin 3)) (hl : l.length ≤ d) :
      sG i (l.map axis) ≤ W d := by
    simpa only [hRinv,one_pow,mul_one,W] using hLogcap d i l hl
  have hWfixed : W (b+1) ≤ P^k := by
    have har : |a| ≤ P := (ha.trans (by norm_num : (3:ℝ)/2 ≤ 2)).trans hP
    calc
      _ ≤ P*P^((b+2)^2) := mul_le_mul har (pow_le_pow_left₀ zero_le_two hP _)
        (by positivity) hPpos.le
      _ = P^ell := by dsimp only [ell]; rw [pow_succ']; ring
      _ ≤ _ := hPow (by dsimp only [k]; omega)
  have hWtop : W (n+1) ≤ Z k := by
    have har : |a| ≤ P := (ha.trans (by norm_num : (3:ℝ)/2 ≤ 2)).trans hP
    have hTwo : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    have hE' : (2:ℝ)^((n+2)^2) ≤ Real.exp θ := by
      refine (pow_le_pow_left₀ zero_le_two hTwo _).trans ?_
      rw [← Real.exp_nat_mul,mul_one]
      apply Real.exp_le_exp.mpr
      push_cast
      have h : ((n:ℝ)+2)^2 ≤ ((n:ℝ)+2)^3 :=
        pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by decide)
      exact h.trans (hCost n)
    have hz : W (n+1) ≤ Z 1 := by
      have hp : P ≤ P^(n+2) := by simpa only [pow_one] using hPow (show 1 ≤ n+2 by omega)
      simpa only [W,Z,Nat.one_mul,Nat.cast_one,one_mul] using
        (mul_le_mul (har.trans hp) hE' (by positivity) (by positivity))
    exact hz.trans (hZmono (by dsimp only [k]; omega))
  obtain ⟨U,hU,hUr,hUlow,hUhigh⟩ := hRegular
    (A₀ := D₀) (A₁ := D₁) (D₀ := D₀) (D₁ := D₁) (Dg₀ := W (b+1)) (Dg₁ := W (n+1))
    (off := B (n+1)) (fBase := S b) (fTop := S (n+1)) (prev := prev.sobolevSize n)
    hP hbn Yp J₀ hJ Vr hvcoeff
    (fun i => Eventually.of_forall fun t => hVs t i) hVm hVsup Vjets Zs Rs Ps Qs Fs H
    hZs hRs hPs hQs hFs hMom (pow_pos hPpos _) (mul_nonneg (hZ₀' _) (hHnorm _))
    hUpos hUtop hUpos hUtop (hSpos (n+1)) (fun i => (hVjets i).mono fun t h => ⟨h.1,h.2.1,
      fun l hl => (h.2.2.1 l hl).trans (hPow (by dsimp only [k]; omega)),
      fun l hl => (h.2.2.2 l hl).trans (mul_le_mul_of_nonneg_right
        ((hGcost dV).trans (hZmono (by dsimp only [k]; omega))) (hHnorm _))⟩)
    hIco hIco' hIrest hIrest' (fun i l hl => hFbound i (n+1) l hl)
    Cj DC g Dg hCj hDC hg hDg W₀ hReg hAdiff (fun t i => (hGsm t i).1) hAp sG hGcap hAm hGm
    Ai (pow_pos hPpos _) (mul_nonneg (hZ₀' _) (hHnorm _)) (by dsimp only [W]; positivity)
    (by dsimp only [W]; positivity) hAi (hWcap _) (hWcap _) hPpos.le hLower G₀ S₀ hS₀ hG₀
    (hHnorm _) (hSpos _) (hSpos _) hPrev le_rfl le_rfl le_rfl le_rfl hWtop
    (mul_le_mul_of_nonneg_right (hPow (by dsimp only [k]; omega)) (hSpos _))
    (mul_le_mul_of_nonneg_right (hPow (by dsimp only [k]; omega)) (hSpos _))
    (hPressLow.trans (mul_le_mul_of_nonneg_right (hPow (by dsimp only [k]; omega)) (hSpos _)))
    (mul_le_mul_of_nonneg_right (hZmono (by dsimp only [k]; omega)) hRhs)
    (mul_le_mul_of_nonneg_right (hZmono (by dsimp only [k]; omega)) hRhs)
    (hPressTop.trans (mul_le_mul (hZmono (by dsimp only [k]; omega))
      (add_le_add (add_le_add (hSle _ (Nat.le_succ n)) le_rfl) le_rfl)
      (add_nonneg (add_nonneg (hSpos _) hPrev) (mul_nonneg (hHnorm _) (hSpos _))) (hZ₀' _)))
    (le_mul_of_one_le_left (hSpos _) ((one_le_pow₀ hP₁).trans (hPZ _))) hWfixed
    (fun i l hl => hFbound i b l hl)
  let w₀ := P^k*S b
  let w₁ := Z k*rhs
  have hw₀ : 0 ≤ w₀ := mul_nonneg (pow_nonneg hPpos.le _) (hSpos _)
  have hw₁ : 0 ≤ w₁ := mul_nonneg (hZ₀' _) hRhs
  have hRt := Real.sqrt_pos.mpr hT
  have hTraceFactor {x B : ℝ} (h : Real.sqrt T*x ≤ B) :
      x ≤ (Real.sqrt T)⁻¹*B := by
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hRt.le)
    rwa [← mul_assoc,inv_mul_cancel₀ hRt.ne',one_mul] at h'
  have hUpper₀ (j : Bool × Fin 3) (t : I) (l : ℕ) (hl : l ≤ b) :
      spatialWordMaximum (fun k => Wval j k t) l ≤ w₀ := by
    calc
      _ ≤ (Real.sqrt T)⁻¹*(P^dI₀*S b) := hTraceFactor (hWlo j t l hl)
      _ ≤ P^a₀*(P^dI₀*S b) := mul_le_mul_of_nonneg_right hTinv (by positivity)
      _ = P^(a₀+dI₀)*S b := by rw [pow_add,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hPow (by dsimp only [k]; omega)) (hSpos _)
  have hUpper₁ (j : Bool × Fin 3) (t : I) (l : ℕ) (hl : l ≤ n) :
      spatialWordMaximum (fun k => Wval j k t) l ≤ w₁ := by
    have h := (hWhi j t l hl).trans hInputGrowth
    calc
      _ ≤ (Real.sqrt T)⁻¹*(Z dI₁*rhs) := hTraceFactor h
      _ ≤ Z a₀*(Z dI₁*rhs) := mul_le_mul_of_nonneg_right (hTinv.trans (hPZ _)) (by positivity)
      _ = Z (a₀+dI₁)*rhs := by rw [← mul_assoc,hZproduct]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hZmono (by dsimp only [k]; omega)) hRhs
  have hWreal (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, ((W₁ i : Graph T L²c).fst t x).re = G₁ (t,x) i := by
    have g := hG₁ i
    rw [slabVolume_eq_prod] at g
    filter_upwards [hS₁ i,Measure.ae_ae_eq_curry_of_prod g] with t ht hg
    filter_upwards [ht,hg] with x hx he
    exact (congrArg Complex.re hx).symm.trans he
  obtain ⟨V,hVreg,hVinit,hVrep,hVlow,hVhigh⟩ :=
    hValue hT hR hP hvSlice' hcS hγSlice' hRange hb hbn Bg Γ E
      (fun t l e hl => hBg t l e (lt_of_lt_of_le hl (le_max_left _ _))) (fun t l e hl => hΓ t l e (lt_of_lt_of_le hl (le_max_left _ _)))
      hBg₀' hΓ₀' Wval hWval hWinit (fun i => (W₁ i : Graph T L²c).fst)
      (M Z₀) (fun j => M (Q₀ j)) G₁ hWreal hWz hWq hCj hg hVal hw₀ hw₁ hUpper₀ hUpper₁
  obtain ⟨hVl,hVh⟩ := hValueBudget hP ha hbn B (weightedInverseBackgroundSobolevNorm_monotone Bg Γ E)
    hHnorm (hFixed.trans (hPow (by dsimp only [k]; omega))) hw₀ hw₁ (hSpos _) hRhs le_rfl le_rfl hOff
  have hAll := finiteJacobi_twoSource_budget (n := n) hP hθ₀ hRt.le hTs hRhs (hSpos _)
      (norm_nonneg (spatialSobolevTraceSize V b)) (norm_nonneg (spatialSobolevTraceSize V (n+1)))
      hUlow (hVlow.trans hVl) hUhigh (hVhigh.trans hVh)
  refine ⟨G₀,G₁,U,V,?_,hU,hVreg,hUr,hVrep,hVinit,hAll⟩
  intro φ
  apply Eq.trans _ (hWeak φ)
  apply congrArg (fun value : ℝ => value+_)
  apply integral_congr_ae
  filter_upwards [hClosedTime] with z hz
  simp only [materialDerivative,spatialDivergence,hV z.1 hz]

end ChaplyginBlowup.Acoustic
