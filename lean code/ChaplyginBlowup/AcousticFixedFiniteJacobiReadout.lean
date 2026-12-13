import ChaplyginBlowup.AcousticFixedJacobiGraphInputs
import ChaplyginBlowup.AcousticFixedJacobiSourceReadout
import ChaplyginBlowup.AcousticFixedMaterialMassFromBackground

/-! Fixed-order spatial jets of the actual real ordinary source in the
finite material decomposition of the same physical predecessor. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev Variational

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 28500000 in
theorem PhysicalInverseSpatialReadout.exists_fixed_finiteOriginalJacobiRegularSource_on_decomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : OrthonormalBasis ι ℝ AcousticFibre)
    (b a₀ : ℕ) (hb : 5 ≤ b) :
    ∃ d : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ {T P a R : ℝ} (hT : 0 < T), 2 ≤ P → 1 ≤ R → |a| ≤ (3:ℝ)/2 →
    Real.sqrt T ≤ P^a₀ → ∀ {n : ℕ}, n < b →
    ∀ {c f f' β : SpaceTime → ℝ} {v X F J' : SpaceTime → Space}
      {G : MassSlabL2 T (fun z => (c z)⁻¹)}
      (J : OrdinaryJacobiSolution X v (fun z => (c z)⁻¹) β G)
      (Y : AcousticDriveSolution T hT c v f' J') (prev : PhysicalInverseSpatialReadout J Y n),
    let I := Icc (0:ℝ) T
    let τ := timeMeasure T
    let s := projIcc 0 T hT.le
    let γ (w : SpaceTime) := spatialDivergence v w-materialDerivative v c w/c w
    ContinuousOn c (I ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)) →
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
    ∀ {Bcap : ℝ}, 0 ≤ Bcap →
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
    let A (i : Fin 3) (j : (Bool × Fin 3) ⊕ Bool) (t : ℝ) : Space → ℂ :=
      match j with
      | .inl (false,k) => C t i k
      | .inl (true,k) => DC t i k
      | .inr false => Dg t i
      | .inr true => g t i
    (∀ i j t, ContDiff ℝ ∞ (A i j t)) →
    ∀ (cap : Fin 3 → ((Bool × Fin 3) ⊕ Bool) → List Space → ℝ),
    (∀ i j l, 0 ≤ cap i j l) →
    (∀ i j l, l.length ≤ n+1 → ∀ t x, ‖orderedDerivative l (A i j t) x‖ ≤ cap i j l) →
    (∀ i j l, l.length ≤ n+1 → AEStronglyMeasurable
      (fun z : SpaceTime => orderedDerivative l (A i j z.1) z.2) (τ.prod (volume : Measure Space))) →
    (∀ i j (w : List (Fin 3)), w.length ≤ n+1 → ∀ᵐ t ∂τ, ∀ x,
      ‖orderedDerivative (w.map axis) (A i j t) x‖ ≤ Bcap) →
    ∀ {ρ : SpaceTime → ℝ} {Cmass : ℝ}, 0 ≤ Cmass → slabVolume T ≤ ENNReal.ofReal Cmass • slabMassMeasure T ρ →
    ∀ (G₀ : MassSlabL2 T ρ) (W : Fin 3 → TimeL2 T L²c) (S : Fin 3 → SpaceTime → ℂ),
    (∀ i, ∀ᵐ t ∂τ, (fun x => S i (t,x)) =ᵐ[volume] W i t) →
    (∀ i, ∀ᵐ z ∂slabVolume T, (S i z).re = G₀ z i) →
    (∀ i, ∀ᵐ t ∂τ, W i t = finiteJacobiRegularSourceL2 (hV t) (hC t) (hDC t) (hg t) (hDg t)
      (L Z₀ t) (r t) (L P₀ t) (fun j => L (Q₀ j) t) (fun j => F₀ j t) (fun j => H₀ j t) i) →
    ∃ U : List Space → HilbertSpatialL2 (TimeL2 T Space),
      HasSpatialWeakDerivativesTo (n+1) U ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (U []) t x = G₀ (t,x)) ∧
      ∀ w : List (Fin 3), w.length ≤ n+1 →
        ‖U (w.map axis)‖ ≤ K*(weightedInverseSourceSobolevNorm src (n+1)+(2:ℝ)^w.length*(3:ℝ)^(w.length+1)*
          (Bcap*(P^d*(weightedInverseSourceSobolevNorm src n+prev.sobolevSize n)))) := by
  obtain ⟨dI,hInputs⟩ := PhysicalInverseSpatialReadout.exists_fixedJacobiInputs_on_finiteGraph A b a₀
  obtain ⟨dR,hResidual⟩ := AcousticDriveSolution.exists_fixedMaterialMass_timeJets_on_finiteGraph b a₀ hb
  obtain ⟨dG,K,hK,hRegular⟩ := exists_fixed_finiteOriginalJacobiRegularSource_spatialJets b a₀
  refine ⟨dG+dR+dI,K,hK,?_⟩
  intro T P a R hT hP hR ha hT₀ n hn c f f' β v X F J' G J Y prev I τ s γ hCont hcJoint hc hv hγ hRange
    Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ B hMass Z₀ P₀ Q₀ J₀ H₀ F₀ hZ hP' hQ hJ hF L V
    hV hGraph p q e δ z₀ b₀ he hδ hWeak B₀ r hB₀ hr Bcap hBcap rawC rawg rawDC rawDg C g DC Dg
    hC hDC hg hDg Coeff hA cap hCap₀ hCap hMeas hCoef ρ Cmass hCmass hLower G₀ W S hS hReal hFormula
  obtain ⟨Z,Cs,Fscalar,Q,U,H,Fvector,hZ₀,hCs₀,hQ₀,hH₀,hFv₀,hU₀,hFs₀,hZjets,hCs,hQjets,hUjets,hHjets,
    hFs,hFv,hIn,hForce⟩ := hInputs (c := c) (f := f) (F := F) (γ := γ) hT hP hR ha hT₀ hn.le
      J Y prev hCont hc hv hγ hRange Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow src hSrc hSrc₀ hMass
      Z₀ P₀ Q₀ J₀ H₀ F₀ hZ hP' hQ hJ hF (fun t i j => hV t j [i] (by simp)) hGraph
  let S₀ := weightedInverseSourceSobolevNorm src n+prev.sobolevSize n
  let M₀ := P^dI*S₀
  have hP₀ : 0 ≤ P := zero_le_two.trans hP
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hSrc₀n := weightedInverseSourceSobolevNorm_nonneg src n
  have hPrev : 0 ≤ prev.sobolevSize n := (norm_nonneg _).trans (prev.traceNorms_le_sobolevSize n).1
  have hS₀ : 0 ≤ S₀ := add_nonneg hSrc₀n hPrev
  have hM₀ : 0 ≤ M₀ := mul_nonneg (pow_nonneg hP₀ _) hS₀
  have hSm : weightedInverseSourceSobolevNorm src n ≤ M₀ :=
    (le_add_of_nonneg_right hPrev).trans (le_mul_of_one_le_left hS₀ (one_le_pow₀ hP₁))
  have hZrep : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z [] t x = (z₀ (t,x):ℂ) := by
    rw [hZ₀]
    exact complexify_timeL2_of_rep Z₀ z₀ hZ
  have hQrep (i : Fin 3) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i [] t x = (q (t,x) i:ℂ) := by
    rw [hQ₀ i]
    exact complexify_timeL2_of_rep (Q₀ i) (fun w => q w i) (hQ i)
  have hr' : ∀ᵐ t ∂τ, r t = L B₀ t-∑ i, scalarCoefficientL2 (hV t i [i] (by simp)) (Z [] t) := by
    rw [hZ₀]
    exact hr
  obtain ⟨rj,hrj₀,hrj,hrjBound⟩ := hResidual (c := c) (f := f) (u := J.velocity) hT hP hR ha hn Y hRange
    hcJoint hc hv hγ Bg Γ E hBg hΓ hBg₀ hΓ₀ hLow he hδ hWeak r (L B₀) Fscalar Z Q U
    (complexify_timeL2_of_rep B₀ b₀ hB₀) (fun t i => hV t i [i] (by simp)) hr'
    (hFs.mono (Nat.le_succ _)) hZjets hQjets hUjets hFs₀ hZrep hQrep hU₀ hM₀
    (fun w hw => ⟨((hForce n w hw).1.trans hSm),(hIn w hw).1,fun i =>
      ⟨((hIn w hw).2.2 i).1,((hIn w hw).2.2 i).2.1⟩⟩)
  let M := P^dR*M₀
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg hP₀ _) hM₀
  have hMM : M₀ ≤ M := le_mul_of_one_le_left hM₀ (one_le_pow₀ hP₁)
  have hWord (w : List (Fin 3)) (hw : w.length ≤ n) :
      ‖Z (w.map axis)‖ ≤ M ∧ ‖rj (w.map axis)‖ ≤ M ∧ ‖Cs (w.map axis)‖ ≤ M ∧
        ∀ i, ‖Q i (w.map axis)‖ ≤ M ∧ ‖H i (w.map axis)‖ ≤ M :=
    ⟨(hIn w hw).1.trans hMM,hrjBound w hw,(hIn w hw).2.1.trans hMM,fun i => by
      obtain ⟨hq,_,hh⟩ := (hIn w hw).2.2 i
      exact ⟨hq.trans hMM,hh.trans hMM⟩⟩
  have hBgBudget : (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ := by
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (3:ℝ)^(b+3))).trans hLow
    unfold weightedInverseBackgroundSobolevNorm
    linarith only [norm_nonneg (spatialSobolevTraceSize Γ (b+3)),norm_nonneg (spatialSobolevTraceSize E (b+2))]
  have hVcl (t : I) : BoundedBesselCoefficientWords (fun j x => (v (t,x) j:ℂ)) := by
    simpa only [V,s,projIcc_of_mem hT.le t.property] using hV (t:ℝ)
  have hFormula' (i : Fin 3) : ∀ᵐ t ∂τ, W i t =
      finiteJacobiRegularSourceL2 (hVcl (s t)) (hC t) (hDC t) (hg t) (hDg t)
        (Z [] t) (rj [] t) (Cs [] t) (fun j => Q j [] t) (fun j => Fvector j [] t) (fun j => H j [] t) i := by
    filter_upwards [hFormula i] with t ht
    rw [hZ₀,hrj₀,hCs₀,ht]
    simp only [hQ₀,hFv₀,hH₀] <;> rfl
  obtain ⟨O,hO,hRep,hNorm⟩ := hRegular (a := a) (R := R) (c := c) (v := v) hT.le hP hn
    hVcl hc hv Bg hBg hBg₀ hBgBudget Z rj Cs Q H Fvector hZjets hrj hCs hQjets hHjets hFv
    hM (weightedInverseSourceSobolevNorm_nonneg src (n+1)) hBcap hWord (fun i w hw => (hForce _ w hw).2 i)
    hC hDC hg hDg hA cap hCap₀ hCap hMeas hCoef hCmass hLower G₀ W S hS hReal hFormula'
  refine ⟨O,hO,hRep,?_⟩
  intro w hw
  simpa only [M,M₀,S₀,pow_add,mul_assoc] using hNorm w hw

end ChaplyginBlowup.Acoustic
