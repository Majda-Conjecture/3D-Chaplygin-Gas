import ChaplyginBlowup.AcousticFiniteJacobiMaterialDecompositionC2
import ChaplyginBlowup.AcousticFixedJacobiRegularSourceBudgetC2
import ChaplyginBlowup.AcousticFixedJacobiValueFromPredecessor
import ChaplyginBlowup.AcousticMassBalanceL2
import ChaplyginBlowup.AcousticBesselSlabCoefficientData
import ChaplyginBlowup.AcousticDriveClosedSlabBackground
import ChaplyginBlowup.ClosedJacobiBesselCoefficientPaths
import ChaplyginBlowup.FiniteJacobiMaterialCoefficientSlab
import ChaplyginBlowup.FiniteJacobiPredecessorVelocityCoefficients
import ChaplyginBlowup.FiniteJacobiRowDataC2
import ChaplyginBlowup.FiniteJacobiStaticClampedSlabC2
import ChaplyginBlowup.JacobiClampedMaterialRowIdentity
import ChaplyginBlowup.AcousticForceMassNorm
import ChaplyginBlowup.JacobiRadialForcing

/-! Fixed-order estimates on the two physical sources of the original
material displacement equation, formed using the same acoustic solution. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions NNReal InnerProductSpace RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational Sobolev

local notation "L²c" => Sobolev.SpatialL2

private theorem scalarCoefficientL2_eq_of_eq {f g : Space → ℂ}
    (h : f = g) (hf : MemLp f ⊤ (volume : Measure Space))
    (hg : MemLp g ⊤ (volume : Measure Space)) (u : L²c) :
    scalarCoefficientL2 hf u = scalarCoefficientL2 hg u := by
  subst g
  rfl

set_option maxHeartbeats 21000000 in
set_option maxRecDepth 6000 in
/-- From the actual predecessor and physical weak balance, construct
the same two sources with the fixed-order bound used by the velocity
estimate. The auxiliary coefficient order is fixed at `b`. -/
theorem PhysicalInverseSpatialReadout.exists_fixedDoubleSources_from_original_slab_contDiffTwo {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (basis : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n < b →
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
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+2) (fun l => E l t)) →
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
    let Hraw (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => ρ (t,x)) Hraw Y.source →
    let χ := conjugatingWeight a R
    MemLp (fun z : SpaceTime => χ z.2 • F z) 2 (slabVolume T) →
    ∀ (Gweight : MassSlabL2 T ρ),
    (Gweight : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] (fun z =>
      χ z.2 • F z+weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)) →
    WeakBalanceOn (Ioo 0 T) Y.state.p (fun z => vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z))
      (fun z => weightedScalarBase a R c f J.velocity z+weightedScalarOperator a R c γ v z (Y.state.p z,Y.state.q z)) →
    ∀ L : ℝ≥0, (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ L) →
    (∀ t ∈ Ioo 0 T, ∀ x, ‖v (t,x)‖ ≤ L ∧ |γ (t,x)| ≤ L ∧ ‖spatialGradient c (t,x)‖ ≤ L) →
    ∃ (G₀ G₁ : MassSlabL2 T ρ) (U₀ : List Space → spaceFirstL2 T)
      (U₁ : List Space → Trace T TimeSobolev.SpatialL2),
      (∀ φ : 𝓓(slabInterior T,Space),
        (∫ y, ⟪G₁ y,materialDerivative v (φ : SpaceTime → Space) y+spatialDivergence v y • φ y⟫ ∂slabVolume T)+
        (∫ y, ⟪(Gweight-G₀ : MassSlabL2 T ρ) y,φ y⟫ ∂slabVolume T) = 0) ∧
      HasSpatialWeakDerivativesTo (n+1) U₀ ∧ (∀ t, HasSpatialWeakDerivativesTo (n+1) (fun l => U₁ l t)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, (slabSpatialSlices T).symm (U₀ []) t x = G₀ (t,x)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, traceExtension hT.le (U₁ []) t x = G₁ (t,x)) ∧
      U₁ [] (leftEndpoint hT.le) = 0 ∧
      labelTimeSobolevNorm U₀ (n+1)+‖spatialSobolevTraceSize U₁ (n+1)‖ ≤
        P^d*(S (n+1)+prev.sobolevSize n) := by
  obtain ⟨_,hVelocity⟩ := exists_finite_predecessorVelocityCoefficients_of_closedSlices b a₀
  obtain ⟨_,_,hStatic⟩ := exists_finite_jacobiStaticCoefficient_clampedSlabC2 basis b a₀
  obtain ⟨_,_,hMaterial⟩ := exists_finite_regularJacobiMaterialCoefficient_slab_contDiffTwo b a₀ hb
  obtain ⟨dRegular,hRegular⟩ :=
    PhysicalInverseSpatialReadout.exists_fixed_finiteJacobiRegular_budget_on_decompositionC2 basis b a₀ hb
  obtain ⟨dValue,hValue⟩ := PhysicalInverseSpatialReadout.exists_fixedJacobiValueTrace_of_finiteSlices basis b a₀
  refine ⟨dRegular+dValue+1,?_⟩
  intro T P a R hT hP hR ha hTs n hn O hO hSlab c f f' v F Kdrive Y I τ ρ γ e hc hv hcS hvS hγx heS hvtS hVpath hVtpath hRange hDecay
    Bg Γ E hBg hΓ hE hBg₀ hΓ₀ hE₀ B hFixed X β Gseed J prev src hSrc hSource S Hraw hPressure
    χ hExternal Gweight hGw hBal L htL hxL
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
  obtain ⟨_,hVs,Vb,_,hVb,_,hVsup,_⟩ :=
    hVelocity (n := b) hT hP le_rfl c v (hv.continuousOn.mono hSlab) hcS hvS Bg Γ E
      (fun t l e hl => hBg t l e (lt_of_lt_of_le hl (by omega))) hBg₀ hFixed
  obtain ⟨hCs,hCm,sC,_,hCcap,_⟩ :=
    hStatic (n := b) hT hP hR ha le_rfl c γ v hRange (hv.mono hSlab) hvS hcS hγx Bg Γ E
      (fun t l e hl => hBg t l e (lt_of_lt_of_le hl (by omega))) (fun t l e hl => hΓ t l e (lt_of_lt_of_le hl (by omega))) hBg₀ hΓ₀ hFixed
  obtain ⟨hGsm,sG,hGcap,hGm,hGrow⟩ :=
    exists_jacobiRegularLogGradient_timeData hT a (zero_lt_one.trans_le hR)
  obtain ⟨_,hDis,sD,_,_,hDcap,hDm,_⟩ :=
    hMaterial (n := b) hT hP hR ha le_rfl hO hSlab c v hc hv hcS hvS heS hDecay Bg Γ E
      (fun t l e hl => hBg t l e (lt_of_lt_of_le hl (by omega)))
      (fun t l e hl => hE t l e (by omega)) hBg₀ hE₀ hFixed
  have hVcap (t : ℝ) (i : Fin 3) (j : ℕ) (hj : j ≤ 3) (x : Space) :=
    hVb t i j (hj.trans (by omega : 3 ≤ b)) x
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
  obtain ⟨hRow,hRowSup,_,cb,_,_,hcb,_,_,_,_⟩ :=
    finiteJacobiRowData_of_spatialCapsC2 (a := a) hT (zero_lt_one.trans_le hR) v (hv.mono hSlab)
      (fun t i => hvcoeff t i [] (by decide)) (fun i => Vb i 0) hVr hRowS hRowM cap (fun i j => sD i j [])
      hRowC (fun t i j => (hDis i j t).2)
      (fun t i j x => hDcap i j [] (by simp only [List.length_nil]; omega) t x)
      (fun i j => hDm i j [])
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
  have hFrep (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, F₀ i t x = (Fω (t,x) i:ℂ) := by
    filter_upwards [hF i,Measure.ae_ae_eq_curry_of_prod hFv] with t ht htF
    filter_upwards [ht,htF] with x hx he
    exact hx.symm.trans (congrArg (fun w : Space => (w i : ℂ)) he)
  have hBrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, Breal t x =
      c (t,x)*(Y.source.p (t,x)+2*γ (t,x)*Y.state.p (t,x))+timePartial c (t,x)*Y.state.p (t,x)-
      ⟪spatialGradient c (t,x),vectorFlux (c (t,x)) (v (t,x)) (Y.state.q (t,x)) (Y.state.p (t,x))⟫_ℝ := by
    filter_upwards [hBs,ae_timeInterior T] with t hb ht
    filter_upwards [hb] with x hx
    have hγAt : spatialDivergence v' (t,x)-materialDerivative v' c (t,x)/c (t,x) = γ (t,x) :=
      hγId t (Ioo_subset_Icc_self ht) x
    simpa only [hState,hSrcY,hV t (Ioo_subset_Icc_self ht),hγAt] using hx.symm
  have hγOpenOriginal : ContinuousOn γ interior :=
    hγClosed.mono (Set.prod_mono Ioo_subset_Icc_self (Subset.rfl : (univ : Set Space) ⊆ univ))
  obtain ⟨hMassSource,hDrive⟩ := Y.weightedMassSources_memLp_of_balance (a := a) (R := R)
    (u := J.velocity) (f := f) hγOpenOriginal hγx Γ (fun t l e hl => hΓ t l e (by omega)) hΓ₀ hBal

  let materialRow (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
    Complex.ofReal (directional (1,0) (jacobiBesselValueCoefficient a R v i j) (t,x)) +
      ∑ k : Fin 3, partialCoeff (axis k)
        (fun y => (jacobiBesselValueCoefficient a R v i j (t,y):ℂ)) x * (v (t,x) k:ℂ)
  let DCo (t : ℝ) : Fin 3 → Fin 3 → Space → ℂ :=
    if t ∈ Ioo 0 T then fun i j => materialRow i (true,j) t else 0
  let Dgo (t : ℝ) : Fin 3 → Space → ℂ :=
    if t ∈ Ioo 0 T then fun i => materialRow i (false,0) t else 0
  have hDeq (t : ℝ) (ht : t ∈ Ioo 0 T) (i : Fin 3) (j : Bool × Fin 3) :
      rowD i j t = materialRow i j t := by
    funext x
    exact jacobiBesselMaterialRow_clampTime_eq_on_openSlab hT.le a R v i j ⟨ht,mem_univ x⟩
  have hDCo (t : ℝ) (i j : Fin 3) : MemLp (DCo t i j) ⊤ vol := by
    by_cases ht : t ∈ Ioo 0 T
    · simpa only [DCo,if_pos ht,← hDeq t ht i (true,j)] using hDC t i j
    · simpa only [DCo,if_neg ht,Pi.zero_apply] using (MemLp.zero : MemLp (0 : Space → ℂ) ⊤ vol)
  have hDgo (t : ℝ) (i : Fin 3) : MemLp (Dgo t i) ⊤ vol := by
    by_cases ht : t ∈ Ioo 0 T
    · simpa only [Dgo,if_pos ht,← hDeq t ht i (false,0)] using hDg t i
    · simpa only [Dgo,if_neg ht,Pi.zero_apply] using (MemLp.zero : MemLp (0 : Space → ℂ) ⊤ vol)
  have hRegularForm (i : Fin 3) : ∀ᵐ t ∂τ, W₀ i t =
      finiteJacobiRegularSourceL2 (hvcoeff t) (hCj t) (hDCo t) (hg t) (hDgo t)
        (M Z₀ t) (r t) (M P₀ t) (fun j => M (Q₀ j) t) (fun j => F₀ j t) (fun j => H j t) i := by
    filter_upwards [hForm i,ae_timeInterior T] with t hf ht
    have hCmul (i j : Fin 3) (u : L²c) :
        scalarCoefficientL2 (hDC t i j) u = scalarCoefficientL2 (hDCo t i j) u :=
      scalarCoefficientL2_eq_of_eq
        (show DC t i j = DCo t i j by
          simpa only [DCo,if_pos ht] using hDeq t ht i (true,j))
        (hDC t i j) (hDCo t i j) u
    have hGmul (i : Fin 3) (u : L²c) :
        scalarCoefficientL2 (hDg t i) u = scalarCoefficientL2 (hDgo t i) u :=
      scalarCoefficientL2_eq_of_eq
        (show Dg t i = Dgo t i by
          simpa only [Dgo,if_pos ht] using hDeq t ht i (false,0))
        (hDg t i) (hDgo t i) u
    change W₀ i t = finiteJacobiRegularSourceL2 (hvcoeff t) (hCj t) (hDC t)
      (hg t) (hDg t) (M Z₀ t) (r t) (M P₀ t) (fun j => M (Q₀ j) t)
      (fun j => F₀ j t) (fun j => H j t) i at hf
    simp only [hf,finiteJacobiRegularSourceL2,hCmul,hGmul]
  obtain ⟨U₀,hU₀,hU₀rep,hU₀bound⟩ :=
    hRegular (f := f) (F := F) hT hP hR ha hTs hn J Y prev hO hSlab hc hv hcS hvS hγx hRange
      heS hDecay Bg Γ E hBg hΓ hE hBg₀ hΓ₀ hE₀ hFixed src hSrc hSource hPressure
      Z₀ P₀ Q₀ J₀ H F₀ (hZ.mono fun _ ht => ht.symm) (hPow.mono fun _ ht => ht.symm)
      (fun i => (hQ i).mono fun _ ht => ht.symm) (fun i => (hJ i).mono fun _ ht => ht.symm)
      hFrep hvcoeff hH hMassSource hDrive hBal Breal r hBrep hr
      hCj hDCo hg hDgo hPpos.le hLower G₀ W₀ S₀ hS₀ hG₀ hRegularForm

  have hWreal (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂vol, ((W₁ i : Graph T L²c).fst t x).re = G₁ (t,x) i := by
    have h := hG₁ i
    rw [slabVolume_eq_prod] at h
    filter_upwards [hS₁ i,Measure.ae_ae_eq_curry_of_prod h] with t ht hg
    filter_upwards [ht,hg] with x hx he
    exact (congrArg Complex.re hx).symm.trans he
  have hValueForm (i : Fin 3) : ∀ᵐ t ∂τ,
      ∃ (hC : ∀ j, MemLp (fun x => (jacobiBesselValueCoefficient a R v i (true,j) (t,x):ℂ)) ⊤ vol)
        (hg' : MemLp (fun x => (jacobiBesselValueCoefficient a R v i (false,0) (t,x):ℂ)) ⊤ vol),
        (W₁ i : Graph T L²c).fst t =
          (∑ j, scalarCoefficientL2 (hC j) (besselGradientL2 j (M Z₀ t)))+
            scalarCoefficientL2 hg' (besselDivergenceL2 (fun j => M (Q₀ j) t)) := by
    filter_upwards [hVal i,ae_timeInterior T] with t hf ht
    have hRowEq (j : Bool × Fin 3) :
        row i j t = fun x => (jacobiBesselValueCoefficient a R v i j (t,x):ℂ) := by
      funext x
      change (jacobiBesselValueCoefficient a R (v ∘ clampTime hT.le) i j (t,x):ℂ) = _
      rw [jacobiBesselValueCoefficient_clampTime hT.le]
      change (jacobiBesselValueCoefficient a R v i j (clampTime hT.le (t,x)):ℂ) = _
      rw [clampTime_eq_of_mem hT.le (Ioo_subset_Icc_self ht)]
    have hC (j : Fin 3) : MemLp (fun x => (jacobiBesselValueCoefficient a R v i (true,j) (t,x):ℂ)) ⊤ vol := by
      rw [← hRowEq (true,j)]
      exact hCj t i j
    have hg' : MemLp (fun x => (jacobiBesselValueCoefficient a R v i (false,0) (t,x):ℂ)) ⊤ vol := by
      rw [← hRowEq (false,0)]
      exact hg t i
    refine ⟨hC,hg',?_⟩
    change (W₁ i : Graph T L²c).fst t = _ at hf
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact scalarCoefficientL2_eq_of_eq (hRowEq (true,j)) (hCj t i j) (hC j) _
  obtain ⟨U₁,hU₁,hU₁init,hU₁rep,hU₁bound⟩ :=
    hValue hT hR hP ha hn.le J Y prev hRange hvS hcS hγx Bg Γ E hBg hΓ hBg₀ hΓ₀ hFixed
      G₁ (fun i => (W₁ i : Graph T L²c).fst) Z₀ Q₀ hZ hQ hWreal hValueForm
  refine ⟨G₀,G₁,U₀,U₁,?_,hU₀,hU₁,hU₀rep,hU₁rep,hU₁init,?_⟩
  · intro φ
    apply Eq.trans _ (hWeak φ)
    apply congrArg (fun value : ℝ => value+_)
    apply integral_congr_ae
    filter_upwards [hClosedTime] with z hz
    simp only [materialDerivative,spatialDivergence,hV z.1 hz]
  · have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).2
    let rhs := S (n+1)+prev.sobolevSize n
    have hS : 0 ≤ S (n+1) := weightedInverseSourceSobolevNorm_nonneg src (n+1)
    have hrhs : 0 ≤ rhs := add_nonneg hS hPrev
    have hP₁ := one_le_two.trans hP
    have h₀ := pow_le_pow_right₀ hP₁ (show dRegular ≤ dRegular+dValue by omega)
    have h₁ := pow_le_pow_right₀ hP₁ (show dValue ≤ dRegular+dValue by omega)
    calc
      _ ≤ P^dRegular*rhs+P^dValue*prev.sobolevSize n := add_le_add hU₀bound hU₁bound
      _ ≤ P^(dRegular+dValue)*rhs+P^(dRegular+dValue)*rhs := add_le_add
        (mul_le_mul_of_nonneg_right h₀ hrhs)
        (mul_le_mul h₁ (le_add_of_nonneg_left hS) hPrev (by positivity))
      _ = 2*P^(dRegular+dValue)*rhs := by ring
      _ ≤ P^(dRegular+dValue+1)*rhs := by
        rw [pow_succ, mul_comm (P^(dRegular+dValue)) P]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hP (pow_nonneg hPpos.le _)) hrhs

end ChaplyginBlowup.Acoustic
