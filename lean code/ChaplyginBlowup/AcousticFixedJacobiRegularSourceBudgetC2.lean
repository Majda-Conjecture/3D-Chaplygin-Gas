import ChaplyginBlowup.AcousticFixedFiniteJacobiCoefficientCaps
import ChaplyginBlowup.AcousticFixedJacobiRegularBudget

/-! Fixed-order Sobolev budget of the original ordinary source on the finite material decomposition. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev Variational

local notation "L²c" => Sobolev.SpatialL2

set_option maxRecDepth 4500 in
set_option maxHeartbeats 22000000 in
theorem PhysicalInverseSpatialReadout.exists_fixed_finiteJacobiRegular_budget_on_decompositionC2
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ aSource : ℕ, ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n < b →
    ∀ {c f f' β : SpaceTime → ℝ} {v X F J' : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' J') (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let s := projIcc 0 T hT.le
    let γ (w : SpaceTime) := spatialDivergence v w-materialDerivative v c w/c w
    ∀ {O : Set SpaceTime}, IsOpen O → I ×ˢ (univ : Set Space) ⊆ O →
    ContDiffOn ℝ 2 c O → ContDiffOn ℝ 2 v O →
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) → (∀ t : I, ContDiff ℝ ∞ (fun x => γ (t,x))) →
    (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    let eMom := momentumResidual (fun z => (c z)⁻¹) v
    (∀ t : I, ContDiff ℝ ∞ (fun x => eMom (t,x))) →
    (∀ t ∈ Ioo 0 T, Tendsto (fun x => eMom (t,x)) (cocompact Space) (𝓝 0)) →
    ∀ (Bg : List Space → Trace T EnergySpace) (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
      (E : List Space → Trace T (HilbertSpatialL2 SpatialMatrixEntries)),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+3) (fun l => Γ l t)) →
    (∀ t, HasSpatialWeakDerivativesTo (b+2) (fun l => E l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (∀ t, (Γ [] t : Space → ℝ) =ᵐ[volume] fun x => γ (t,x)) →
    (∀ t, (E [] t : Space → SpatialMatrixEntries) =ᵐ[volume] fun x =>
      spatialOperatorEntries (velocityJacobian eMom (t,x))) →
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
    let V (t : ℝ) (j : Fin 3) (x : Space) := (v (s t,x) j:ℂ)
    ∀ (hV : ∀ t, BoundedBesselCoefficientWords (V t)),
    (∀ i, ∀ᵐ t ∂τ, H₀ i t = L (J₀ i) t-
      ∑ j, scalarCoefficientL2 (hV t j [i] (by simp)) (L (Q₀ j) t)) →
    let p := Y.state.p
    let q := Y.state.q
    let e (w : SpaceTime) := Y.source.p w+2*γ w*p w
    let δ (w : SpaceTime) :=
      weightedScalarBase a R c f J.velocity w+weightedScalarOperator a R c γ v w (p w,q w)
    let z₀ (w : SpaceTime) := c w*p w
    let b₀ (w : SpaceTime) := c w*e w+timePartial c w*p w-
      ⟪spatialGradient c w,vectorFlux (c w) (v w) (q w) (p w)⟫
    MemLp e 2 (slabVolume T) → MemLp δ 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun w => vectorFlux (c w) (v w) (q w) (p w)) δ →
    ∀ (B₀ : TimeL2 T ScalarL2) (r : TimeL2 T L²c),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B₀ t x = b₀ (t,x)) →
    (∀ᵐ t ∂τ, r t = L B₀ t-∑ i, scalarCoefficientL2 (hV t i [i] (by simp)) (L Z₀ t)) →
    let rawC (t : ℝ) (i j : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (true,j) (t,x) : ℂ)
    let rawg (t : ℝ) (i : Fin 3) (x : Space) := (jacobiBesselValueCoefficient a R v i (false,0) (t,x) : ℂ)
    let rawDC (t : ℝ) (i j : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (true,j)) (t,x) : ℝ) : ℂ)+
        ∑ k, partialCoeff (axis k) (rawC t i j) x*(v (t,x) k:ℂ)
    let rawDg (t : ℝ) (i : Fin 3) (x : Space) :=
      ((directional (1,0) (jacobiBesselValueCoefficient a R v i (false,0)) (t,x) : ℝ) : ℂ)+
        ∑ k, partialCoeff (axis k) (rawg t i) x*(v (t,x) k:ℂ)
    let C (t : ℝ) := rawC (s t)
    let g (t : ℝ) := rawg (s t)
    let DC (t : ℝ) := if t ∈ Ioo 0 T then rawDC t else 0
    let Dg (t : ℝ) := if t ∈ Ioo 0 T then rawDg t else 0
    ∀ (hC : ∀ t i j, MemLp (C t i j) ⊤ (volume : Measure Space))
      (hDC : ∀ t i j, MemLp (DC t i j) ⊤ (volume : Measure Space))
      (hg : ∀ t i, MemLp (g t i) ⊤ (volume : Measure Space))
      (hDg : ∀ t i, MemLp (Dg t i) ⊤ (volume : Measure Space)),
    ∀ {ρ : SpaceTime → ℝ} {Cmass : ℝ}, 0 ≤ Cmass → slabVolume T ≤ ENNReal.ofReal Cmass • slabMassMeasure T ρ →
    ∀ (G₀ : MassSlabL2 T ρ) (W : Fin 3 → TimeL2 T L²c) (S : Fin 3 → SpaceTime → ℂ),
    (∀ i, ∀ᵐ t ∂τ, (fun x => S i (t,x)) =ᵐ[volume] W i t) →
    (∀ i, ∀ᵐ z ∂slabVolume T, (S i z).re = G₀ z i) →
    (∀ i, ∀ᵐ t ∂τ, W i t = finiteJacobiRegularSourceL2 (hV t) (hC t) (hDC t) (hg t) (hDg t)
      (L Z₀ t) (r t) (L P₀ t) (fun j => L (Q₀ j) t) (fun j => F₀ j t) (fun j => H₀ j t) i) →
    ∃ U : List Space → HilbertSpatialL2 (TimeL2 T Space),
      HasSpatialWeakDerivativesTo (n+1) U ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (U []) t x = G₀ (t,x)) ∧
      labelTimeSobolevNorm U (n+1) ≤ P^aSource*(weightedInverseSourceSobolevNorm src (n+1)+prev.sobolevSize n) := by
  obtain ⟨d,K,hK,hReadout⟩ := PhysicalInverseSpatialReadout.exists_fixed_finiteOriginalJacobiRegularSource_on_decomposition A b a₀ hb
  obtain ⟨eCap,hCaps⟩ := exists_fixed_finiteJacobiCoefficient_caps_of_backgroundC2 A b a₀ hb
  obtain ⟨aSource,hBudget⟩ := exists_fixed_finiteJacobiRegular_labelTimeSobolevNorm_bound b d eCap hK.le
  refine ⟨aSource,?_⟩
  intro T P a R hT hP hR ha hT₀ n hn c f f' β v X F J' G J Y prev I τ s γ O hO hSlab hcC hvC hc hv hγ
    hRange eMom heMom hDecay Bg Γ E hBg hΓ hE hBg₀ hΓ₀ hE₀ hLow src hSrc hSrc₀ B hMass
    Z₀ P₀ Q₀ J₀ H₀ F₀ hZ hP' hQ hJ hF L V hV hGraph p q e δ z₀ b₀ he hδ hWeak B₀ r hB₀ hr
    rawC rawg rawDC rawDg C g DC Dg hC hDC hg hDg ρ Cmass hCmass hLower G₀ W S hS hReal hFormula
  have hP₀ := zero_le_two.trans hP
  have hSub : Ioo 0 T ×ˢ (univ : Set Space) ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  obtain ⟨_,hCoeff⟩ := hCaps hT hP hR ha hO hSlab c γ v hcC hvC hRange hv hc hγ heMom hDecay
    Bg Γ E hBg hΓ hE hBg₀ hΓ₀ hE₀ hLow
  let Coeff (i : Fin 3) (j : (Bool × Fin 3) ⊕ Bool) (t : ℝ) : Space → ℂ :=
    match j with
    | .inl (false,k) => C t i k
    | .inl (true,k) => DC t i k
    | .inr false => Dg t i
    | .inr true => g t i
  have hAll (i : Fin 3) (j : (Bool × Fin 3) ⊕ Bool) :
      (∀ t, ContDiff ℝ ∞ (Coeff i j t) ∧ MemLp (Coeff i j t) ⊤ (volume : Measure Space)) ∧
      (∀ l : List Space, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (Coeff i j z.1) z.2)
        (τ.prod (volume : Measure Space))) ∧
      ∃ cap : List Space → ℝ, (∀ l, 0 ≤ cap l) ∧
        (∀ l, l.length ≤ b → ∀ t x, ‖orderedDerivative l (Coeff i j t) x‖ ≤ cap l) ∧
        ∀ w : List (Fin 3), w.length ≤ b → ∀ᵐ t ∂τ, ∀ x,
          ‖orderedDerivative (w.map axis) (Coeff i j t) x‖ ≤ P^eCap := by
    rcases j with ⟨flag,j⟩ | flag
    · cases flag
      · exact hCoeff i (.inl (false,j))
      · simpa only [Coeff,DC,rawDC,rawC,ite_apply,Pi.zero_apply] using hCoeff i (.inl (true,j))
    · cases flag
      · simpa only [Coeff,Dg,rawDg,rawg,ite_apply,Pi.zero_apply] using hCoeff i (.inr false)
      · exact hCoeff i (.inr true)
  choose cap hCap₀ hCap hWord using fun i j => (hAll i j).2.2
  obtain ⟨U,hU,hUrep,hUNorm⟩ := hReadout (c := c) (f := f) (F := F) hT hP hR ha hT₀ hn J Y prev
    (hcC.continuousOn.mono hSlab) ((hcC.mono hSub).of_le (by norm_num)) hc hv hγ hRange
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ hMass Z₀ P₀ Q₀ J₀ H₀ F₀ hZ hP' hQ hJ hF hV hGraph
    he hδ hWeak B₀ r hB₀ hr (pow_nonneg hP₀ _) hC hDC hg hDg (fun i j t => ((hAll i j).1 t).1)
    cap hCap₀ (fun i j l hl => hCap i j l (by omega)) (fun i j l _ => (hAll i j).2.1 l)
    (fun i j w hw => hWord i j w (by omega)) hCmass hLower G₀ W S hS hReal hFormula
  have hPrev := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).1
  exact ⟨U,hU,hUrep,hBudget hP hn src hPrev (pow_nonneg hP₀ _) le_rfl U hUNorm⟩

end ChaplyginBlowup.Acoustic
