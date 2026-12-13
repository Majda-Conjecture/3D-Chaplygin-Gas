import ChaplyginBlowup.AcousticBesselConservativeSlices
import ChaplyginBlowup.AcousticFixedBesselInputs
import ChaplyginBlowup.AcousticFixedClampedGraphResiduals
import ChaplyginBlowup.AcousticFixedMomentumGraphIdentity
import ChaplyginBlowup.AcousticFixedMomentumResidual

/-! Attach the preceding jets and weighted forcing to their very same
representatives in the original material decomposition. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev Variational

local notation "L²c" => Sobolev.SpatialL2
local notation "Dℂ" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

theorem complexify_timeL2_of_rep {T : ℝ} (W : TimeL2 T ScalarL2) (g : SpaceTime → ℝ)
    (hW : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), W t x = g (t,x)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (complexifySpatialL2.compLpL 2 (timeMeasure T) W) t x = (g (t,x):ℂ) := by
  filter_upwards [complexifySpatialL2.coeFn_compLpL W,hW] with t ht hw
  change (complexifySpatialL2.compLpL 2 (timeMeasure T) W) t = complexifySpatialL2 (W t) at ht
  rw [ht]
  exact complexifySpatialL2_of_rep (Filter.EventuallyEq.symm hw)

set_option maxHeartbeats 28500000 in
private theorem PhysicalInverseSpatialReadout.exists_fixedJacobiInputs_of_physicalMomentum
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n ≤ b →
    ∀ {c f f' γ β : SpaceTime → ℝ} {v X F J' : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' J') (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a₀ →
    ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo (n+1) src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let B (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => (c (t,x))⁻¹) B Y.source →
    ∀ (Z₀ P₀ : TimeL2 T ScalarL2) (Q₀ : Fin 3 → TimeL2 T ScalarL2) (H₀ F₀ : Fin 3 → TimeL2 T L²c),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z₀ t x = c (t,x)*Y.state.p (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), P₀ t x = c (t,x)^3*Y.state.p (t,x)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q₀ i t x = Y.state.q (t,x) i) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F₀ i t x = ((conjugatingWeight a R x • F (t,x)) i:ℂ)) →
    let L := complexifySpatialL2.compLpL 2 τ
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), H₀ i t x =
      (((Y.source.q (t,x)-(velocityJacobian v (t,x)).adjoint (Y.state.q (t,x))) i:ℝ):ℂ)) →
    ∃ (Z Yc Fscalar : List Space → TimeL2 T L²c) (Q U H Fvector : Fin 3 → List Space → TimeL2 T L²c),
      Z [] = L Z₀ ∧ Yc [] = L P₀ ∧ (∀ i, Q i [] = L (Q₀ i)) ∧
      (∀ i, H i [] = H₀ i) ∧ (∀ i, Fvector i [] = F₀ i) ∧
      (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (J.velocity (t,x) i:ℂ)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Fscalar [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n Yc ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) Fscalar ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (Fvector i)) ∧
      (∀ w : List (Fin 3), w.length ≤ n →
        let M := P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n)
        ‖Z (w.map axis)‖ ≤ M ∧ ‖Yc (w.map axis)‖ ≤ M ∧
          ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖U i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M) ∧
      ∀ k (w : List (Fin 3)), w.length ≤ k → ‖Fscalar (w.map axis)‖ ≤ weightedInverseSourceSobolevNorm src k ∧
        ∀ i, ‖Fvector i (w.map axis)‖ ≤ weightedInverseSourceSobolevNorm src k := by
  obtain ⟨d₀,hInputs⟩ := PhysicalInverseSpatialReadout.exists_fixedBesselInputs_timeJets A b a₀
  obtain ⟨d₁,hMom⟩ := PhysicalInverseSpatialReadout.exists_fixedMomentumResidual_timeJets A b a₀
  let d := max d₀ d₁
  refine ⟨d,?_⟩
  intro T P a R hT hP hR ha hT₀ n hn c f f' γ β v X F J' G J Y prev I τ hCont hc hv hγ hRange
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ B hMass Z₀ P₀ Q₀ H₀ F₀ hZ hP' hQ hF L hGraph
  have hBgBudget : (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (3:ℝ)^(b+3))).trans hLow
    unfold weightedInverseBackgroundSobolevNorm
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  obtain ⟨Z,C,Q,U,hZ₀,hC₀,hQ₀,hU₀,hZw,hCw,hQw,hUw,hInputNorm⟩ :=
    hInputs hT hP hT₀ hn J Y prev hc hv hRange Bg hBg hBg₀ hBgBudget Z₀ P₀ Q₀ hZ hP' hQ
  obtain ⟨H,hH,hHw,hHnorm⟩ := hMom hT hP hR ha hT₀ hn J Y prev hCont hc hv hγ hRange Bg Γ E
    hBg hΓ hBg₀ hΓ₀ hLow src (hSrc.mono (Nat.le_succ n)) hSrc₀ hMass
  obtain ⟨Fscalar,Fvector,hFsw,hFvw,hFs₀,hFv,hFNorm⟩ := exists_weightedInverseBesselForcing_timeJets f F src hSrc hSrc₀
  have hH₀ (i : Fin 3) : H i [] = H₀ i := by
    apply Lp.ext
    filter_upwards [hH i,hGraph i] with t ht h₀
    apply Lp.ext
    filter_upwards [ht,h₀] with x hx hx'
    exact hx.trans hx'.symm
  have hFv₀ (i : Fin 3) : Fvector i [] = F₀ i := by
    apply Lp.ext
    filter_upwards [hFv i,hF i] with t ht h₀
    apply Lp.ext
    filter_upwards [ht,h₀] with x hx hx'
    exact hx.trans hx'.symm
  refine ⟨Z,C,Fscalar,Q,U,H,Fvector,hZ₀,hC₀,hQ₀,hH₀,hFv₀,hU₀,hFs₀,hZw,hCw,hQw,hUw,hHw,hFsw,hFvw,?_,hFNorm⟩
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := (show (1:ℝ) ≤ 2 by norm_num).trans hP
  have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).1
  have hSrcP := weightedInverseSourceSobolevNorm_nonneg src n
  let M := weightedInverseSourceSobolevNorm src n+prev.sobolevSize n
  have hInc : P^d₀*prev.sobolevSize n ≤ P^d*M :=
    mul_le_mul (pow_le_pow_right₀ hP₁ (le_max_left _ _)) (le_add_of_nonneg_left hSrcP) hPrev (pow_nonneg hP₀ _)
  have hInc' : P^d₁*M ≤ P^d*M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (le_max_right _ _))
    (add_nonneg hSrcP hPrev)
  intro w hw
  refine ⟨(hInputNorm w hw).1.trans hInc,(hInputNorm w hw).2.1.trans hInc,?_⟩
  intro i
  exact ⟨((hInputNorm w hw).2.2 i).1.trans hInc,((hInputNorm w hw).2.2 i).2.trans hInc,(hHnorm i w hw).trans hInc'⟩

set_option maxHeartbeats 28500000 in
theorem PhysicalInverseSpatialReadout.exists_fixedJacobiInputs_on_originalGraph
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n ≤ b →
    ∀ {c f f' γ β : SpaceTime → ℝ} {v X F J' : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' J') (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let s := projIcc 0 T hT.le
    let V (t : I) (j : Fin 3) (x : Space) := (v (t,x) j:ℂ)
    (∀ t j, boundedSobolevCoefficient 1 (V t j)) →
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a₀ →
    ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo (n+1) src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let B (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => (c (t,x))⁻¹) B Y.source →
    ∀ (Z₀ P₀ : TimeL2 T ScalarL2) (Q₀ J₀ : Fin 3 → TimeL2 T ScalarL2) (H₀ F₀ : Fin 3 → TimeL2 T L²c),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z₀ t x = c (t,x)*Y.state.p (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), P₀ t x = c (t,x)^3*Y.state.p (t,x)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q₀ i t x = Y.state.q (t,x) i) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), J₀ i t x = Y.source.q (t,x) i) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F₀ i t x = ((conjugatingWeight a R x • F (t,x)) i:ℂ)) →
    let L := complexifySpatialL2.compLpL 2 τ
    (∀ i, ∀ᵐ t ∂τ, Dℂ (H₀ i t) = Dℂ (L (J₀ i) t)-
      ∑ j, smulLeftCLM ℂ (partialCoeff (axis i) (V (s t) j)) (Dℂ (L (Q₀ j) t))) →
    ∃ (Z Yc Fscalar : List Space → TimeL2 T L²c) (Q U H Fvector : Fin 3 → List Space → TimeL2 T L²c),
      Z [] = L Z₀ ∧ Yc [] = L P₀ ∧ (∀ i, Q i [] = L (Q₀ i)) ∧
      (∀ i, H i [] = H₀ i) ∧ (∀ i, Fvector i [] = F₀ i) ∧
      (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (J.velocity (t,x) i:ℂ)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Fscalar [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n Yc ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) Fscalar ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (Fvector i)) ∧
      (∀ w : List (Fin 3), w.length ≤ n →
        let M := P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n)
        ‖Z (w.map axis)‖ ≤ M ∧ ‖Yc (w.map axis)‖ ≤ M ∧
          ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖U i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M) ∧
      ∀ k (w : List (Fin 3)), w.length ≤ k → ‖Fscalar (w.map axis)‖ ≤ weightedInverseSourceSobolevNorm src k ∧
        ∀ i, ‖Fvector i (w.map axis)‖ ≤ weightedInverseSourceSobolevNorm src k := by
  obtain ⟨d,h⟩ := PhysicalInverseSpatialReadout.exists_fixedJacobiInputs_of_physicalMomentum A b a₀
  refine ⟨d,?_⟩
  intro T P a R hT hP hR ha hT₀ n hn c f f' γ β v X F J' G J Y prev I τ s V hV hCont hc hv hγ hRange
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ B hMass Z₀ P₀ Q₀ J₀ H₀ F₀ hZ hP' hQ hJ hF L hGraph
  have hMomentum := Y.momentumResidual_ae_eq (fun t => (hv t).differentiable (by simp))
    (fun j => L (J₀ j)) (fun j => L (Q₀ j)) H₀ hV
    (fun j => complexify_timeL2_of_rep (J₀ j) (fun z => Y.source.q z j) (hJ j))
    (fun j => complexify_timeL2_of_rep (Q₀ j) (fun z => Y.state.q z j) (hQ j)) hGraph
  exact h (c := c) (f := f) (f' := f') (γ := γ) (β := β) (v := v) (X := X) (F := F) (J' := J') (G := G)
    hT hP hR ha hT₀ hn J Y prev hCont hc hv hγ hRange
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ hMass Z₀ P₀ Q₀ H₀ F₀ hZ hP' hQ hF hMomentum

set_option maxHeartbeats 28500000 in
theorem PhysicalInverseSpatialReadout.exists_fixedJacobiInputs_on_finiteGraph
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n ≤ b →
    ∀ {c f f' γ β : SpaceTime → ℝ} {v X F J' : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' J') (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (3:ℝ)^(b+3)*weightedInverseBackgroundSobolevNorm (b+2) Bg Γ E ≤ P^a₀ →
    ∀ (src : List Space → TimeL2 T EnergySpace), HasTimeL2SpatialWeakDerivativesTo (n+1) src →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, src [] t x = energyPairMap
      (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) →
    let B (z : SpaceTime) := weightedPressureBase a R v J.velocity F γ z+
      weightedPressureOperator a R c v z (Y.state.p z,Y.state.q z)
    IsMassSource τ (fun t x => (c (t,x))⁻¹) B Y.source →
    ∀ (Z₀ P₀ : TimeL2 T ScalarL2) (Q₀ J₀ : Fin 3 → TimeL2 T ScalarL2) (H₀ F₀ : Fin 3 → TimeL2 T L²c),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z₀ t x = c (t,x)*Y.state.p (t,x)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), P₀ t x = c (t,x)^3*Y.state.p (t,x)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q₀ i t x = Y.state.q (t,x) i) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), J₀ i t x = Y.source.q (t,x) i) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), F₀ i t x = ((conjugatingWeight a R x • F (t,x)) i:ℂ)) →
    let L := complexifySpatialL2.compLpL 2 τ
    let V (t : ℝ) (j : Fin 3) (x : Space) := (v (projIcc 0 T hT.le t,x) j:ℂ)
    ∀ (hV : ∀ t (i j : Fin 3), MemLp (partialCoeff (axis i) (V t j)) ⊤ (volume : Measure Space)),
    (∀ i, ∀ᵐ t ∂τ, H₀ i t = L (J₀ i) t-
      ∑ j, scalarCoefficientL2 (hV t i j) (L (Q₀ j) t)) →
    ∃ (Z Yc Fscalar : List Space → TimeL2 T L²c) (Q U H Fvector : Fin 3 → List Space → TimeL2 T L²c),
      Z [] = L Z₀ ∧ Yc [] = L P₀ ∧ (∀ i, Q i [] = L (Q₀ i)) ∧
      (∀ i, H i [] = H₀ i) ∧ (∀ i, Fvector i [] = F₀ i) ∧
      (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i [] t x = (J.velocity (t,x) i:ℂ)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Fscalar [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) ∧
      HasTimeL2SpatialWeakDerivativesTo n Z ∧ HasTimeL2SpatialWeakDerivativesTo n Yc ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) ∧ (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo n (H i)) ∧ HasTimeL2SpatialWeakDerivativesTo (n+1) Fscalar ∧
      (∀ i, HasTimeL2SpatialWeakDerivativesTo (n+1) (Fvector i)) ∧
      (∀ w : List (Fin 3), w.length ≤ n →
        let M := P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n)
        ‖Z (w.map axis)‖ ≤ M ∧ ‖Yc (w.map axis)‖ ≤ M ∧
          ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖U i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M) ∧
      ∀ k (w : List (Fin 3)), w.length ≤ k → ‖Fscalar (w.map axis)‖ ≤ weightedInverseSourceSobolevNorm src k ∧
        ∀ i, ‖Fvector i (w.map axis)‖ ≤ weightedInverseSourceSobolevNorm src k := by
  obtain ⟨d,h⟩ := PhysicalInverseSpatialReadout.exists_fixedJacobiInputs_of_physicalMomentum A b a₀
  refine ⟨d,?_⟩
  intro T P a R hT hP hR ha hT₀ n hn c f f' γ β v X F J' G J Y prev I τ hCont hc hv hγ hRange
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ B hMass Z₀ P₀ Q₀ J₀ H₀ F₀ hZ hP' hQ hJ hF L V hV hGraph
  have hMomentum := Y.momentumResidual_ae_eq_of_finiteClampedSlices
    (fun t ht => (hv ⟨t,Ioo_subset_Icc_self ht⟩).differentiable (by simp))
    (fun j => L (J₀ j)) (fun j => L (Q₀ j)) H₀ hV
    (fun j => complexify_timeL2_of_rep (J₀ j) (fun z => Y.source.q z j) (hJ j))
    (fun j => complexify_timeL2_of_rep (Q₀ j) (fun z => Y.state.q z j) (hQ j)) hGraph
  exact h (c := c) (f := f) (f' := f') (γ := γ) (β := β) (v := v) (X := X) (F := F) (J' := J') (G := G)
    hT hP hR ha hT₀ hn J Y prev hCont hc hv hγ hRange
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ hMass Z₀ P₀ Q₀ H₀ F₀ hZ hP' hQ hF hMomentum

end ChaplyginBlowup.Acoustic
