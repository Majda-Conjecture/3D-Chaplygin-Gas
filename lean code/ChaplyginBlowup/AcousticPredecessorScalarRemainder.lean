import ChaplyginBlowup.AcousticMaterialMassProducts
import ChaplyginBlowup.PhysicalMassProjection

/-! Estimate the scalar input in the gradient Bessel remainder of the
same acoustic solution. Only spatial derivatives on the time slab enter
this estimate. High coefficients multiply fixed-order field norms. -/

noncomputable section

open Set Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal Distributions InnerProductSpace RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "L²c" => Sobolev.SpatialL2
local notation "Dℂ" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

section
open Sobolev ContinuousLinearMap

set_option maxHeartbeats 10000000 in
theorem AcousticDriveSolution.materialMassResidual_on_slab_ae_eq
    {T a R : ℝ} {hT : 0 < T} {c f f' : SpaceTime → ℝ} {v K u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' K)
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hC : ∀ z ∈ (Ioo 0 T ×ˢ (univ : Set Space)), c z ≠ 0)
    (hv : ∀ t ∈ Ioo 0 T, Differentiable ℝ (fun x : Space => v (t,x)))
    (Z B r : TimeL2 T Sobolev.SpatialL2) :
    let τ := timeMeasure T
    let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    let V (t : ℝ) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let p := Y.state.p
    let q := Y.state.q
    let e (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let d (z : SpaceTime) :=
      weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    let z₀ (z : SpaceTime) := c z*p z
    let b (z : SpaceTime) := c z*e z+timePartial c z*p z-
      ⟪spatialGradient c z,vectorFlux (c z) (v z) (q z) (p z)⟫
    (∀ t ∈ Ioo 0 T, ∀ j, boundedSobolevCoefficient 1 (V t j)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z t x = (z₀ (t,x):ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B t x = (b (t,x):ℂ)) →
    (∀ᵐ t ∂τ, L (r t) = L (B t)-
      ∑ i, smulLeftCLM ℂ (partialCoeff (axis i) (V t i)) (L (Z t))) →
    MemLp e 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) d →
    let F (z : SpaceTime) := (c z)⁻¹*conjugatingWeight a R z.2*f z-
      ⟪g z,u z⟫-⟪g z,q z⟫-(c z)⁻¹*⟪spatialGradient c z,q z⟫+
      (⟪v z,g z⟫+γ z)*z₀ z
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x = (F (t,x):ℂ) := by
  intro τ L V g γ p q e d z₀ b hV hZ hB hr he hd hEq F
  let A (i : Fin 3) (t : ℝ) : Space → ℂ := if t ∈ Ioo 0 T then partialCoeff (axis i) (V t i) else 0
  have hA (i : Fin 3) (t : ℝ) : (A i t).HasTemperateGrowth ∧ MemLp (A i t) ⊤ (volume : Measure Space) := by
    by_cases ht : t ∈ Ioo 0 T
    · simpa only [A,if_pos ht,spatialCoefficientJet] using hV t ht i [i] (by simp)
    · rw [show A i t = (0 : Space → ℂ) from if_neg ht]
      exact ⟨Function.HasTemperateGrowth.zero, MemLp.zero⟩
  have hr₁ : ∀ᵐ t ∂τ, L (r t) = L (B t)-∑ i, smulLeftCLM ℂ (A i t) (L (Z t)) := by
    filter_upwards [ae_timeInterior T,hr] with t ht he
    simpa only [A,if_pos ht] using he
  have hR := timeL2_residual_ae_eq_of_spatial_distributions A hA
    B r (fun _ => Z) (fun z => (b z:ℂ)) (fun _ z => (z₀ z:ℂ)) hr₁ hB (fun _ => hZ)
  have hM := Y.weightedMassRemainder_ae (a := a) (R := R) (f := f) (u := u) hc hC he hd hEq
  have hM' : (fun z => b z-spatialDivergence v z*z₀ z) =ᵐ[τ.prod (volume : Measure Space)] F :=
    slabVolume_eq_prod T ▸ hM
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hR,Measure.ae_ae_of_ae_prod hM',hTime] with t ht hmt hti
  filter_upwards [ht,hmt] with x hx hmx
  have hPartial (i : Fin 3) :
      partialCoeff (axis i) (V t i) x = (fderiv ℝ (fun y => v (t,y)) x (axis i) i : ℂ) := by
    let A := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    have h := (A.hasFDerivAt.comp x ((hv t hti x).hasFDerivAt)).fderiv
    change (fderiv ℝ (fun y => A (v (t,y))) x) (axis i) =
      A (fderiv ℝ (fun y => v (t,y)) x (axis i))
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (axis i)) h
  have hDiv : (∑ i,partialCoeff (axis i) (V t i) x*(z₀ (t,x):ℂ)) =
      (spatialDivergence v (t,x)*z₀ (t,x):ℝ) := by
    simp only [hPartial,Complex.ofReal_mul,spatialDivergence,divergence,Complex.ofReal_sum,Finset.sum_mul]
  simp only [A,if_pos hti] at hx
  rw [hx,hDiv,← Complex.ofReal_sub]
  exact congrArg (fun y : ℝ => (y:ℂ)) hmx

end

private theorem spatialGradient_eq_zero_of_constant_slice {c : SpaceTime → ℝ}
    {t : ℝ} {x : Space} {k : ℝ} (hc : ∀ y : Space, c (t,y) = k) : spatialGradient c (t,x) = 0 := by
  by_cases h : DifferentiableAt ℝ c (t,x)
  · rw [spatialGradient_slice h,show (fun y : Space => c (t,y)) = fun _ => k from funext hc,
      gradient_fun_const]
  · simp only [spatialGradient,fderiv_zero_of_not_differentiableAt h,map_zero]

set_option maxHeartbeats 32000000 in
theorem AcousticDriveSolution.exists_materialMassResidual_timeJets_from_predecessor :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T a R : ℝ} {hT : 0 < T} {b n : ℕ}, 5 ≤ b → b ≤ n →
    ∀ {c f f' : SpaceTime → ℝ} {v J u : SpaceTime → Space}
      (Y : AcousticDriveSolution T hT c v f' J),
    ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)) →
    (∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), c z ≠ 0) →
    (∀ t ∈ Ioo 0 T, Differentiable ℝ (fun x : Space => v (t,x))) →
    ∀ (F Z : List Space → TimeL2 T L²c) (Q U : Fin 3 → List Space → TimeL2 T L²c)
      (B r : TimeL2 T L²c),
    HasTimeL2SpatialWeakDerivativesTo n F → HasTimeL2SpatialWeakDerivativesTo n Z →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (Q i)) →
    (∀ i, HasTimeL2SpatialWeakDerivativesTo n (U i)) →
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v (t,x) i : ℂ)
    let g (w : SpaceTime) := conjugatingLogGradient a R w.2
    let γ (w : SpaceTime) := spatialDivergence v w-materialDerivative v c w/c w
    let p := Y.state.p
    let q := Y.state.q
    let z₀ (w : SpaceTime) := c w*p w
    let e (w : SpaceTime) := Y.source.p w+2*γ w*p w
    let d (w : SpaceTime) :=
      weightedScalarBase a R c f u w+weightedScalarOperator a R c γ v w (p w,q w)
    let bsource (w : SpaceTime) := c w*e w+timePartial c w*p w-
      ⟪spatialGradient c w,vectorFlux (c w) (v w) (q w) (p w)⟫_ℝ
    (∀ t ∈ Ioo 0 T, ∀ j, Sobolev.boundedSobolevCoefficient 1 (V t j)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, F [] t x = (conjugatingWeight a R x*f (t,x):ℝ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Z [] t x = (z₀ (t,x):ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, Q i [] t x = (q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, U i [] t x = (u (t,x) i:ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂volume, B t x = (bsource (t,x):ℂ)) →
    (∀ᵐ t ∂τ, Dℂ (r t) = Dℂ (B t)-
      ∑ i, smulLeftCLM ℂ (Sobolev.partialCoeff (axis i) (V t i)) (Dℂ (Z [] t))) →
    MemLp e 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun w => vectorFlux (c w) (v w) (q w) (p w)) d →
    let A (j : Fin 3 ⊕ Bool) (t : ℝ) (x : Space) : ℂ :=
      match j with
      | .inl i => (-((c (t,x))⁻¹)*spatialGradient c (t,x) i:ℝ)
      | .inr false => ((c (t,x))⁻¹-1:ℝ)
      | .inr true => (⟪v (t,x),g (t,x)⟫_ℝ+γ (t,x):ℝ)
    let W (i : Fin 3) (x : Space) : ℂ := (-(conjugatingLogGradient a R x i):ℝ)
    (∀ j t, t ∈ Ioo 0 T → ContDiff ℝ ∞ (A j t)) →
    (∀ j t, t ∈ Ioo 0 T → MemLp (A j t) ⊤ (volume : Measure Space)) →
    (∀ i, ContDiff ℝ ∞ (W i) ∧ MemLp (W i) ⊤ (volume : Measure Space)) →
    ∀ (s : (Fin 3 ⊕ Bool) → List Space → ℝ) (w : Fin 3 → List Space → ℝ),
    (∀ j l, 0 ≤ s j l) →
    (∀ j t l x, t ∈ Ioo 0 T → ‖orderedDerivative l (A j t) x‖ ≤ s j l) →
    (∀ i l x, ‖orderedDerivative l (W i) x‖ ≤ w i l) →
    (∀ j l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A j z.1) z.2) μ) →
    ∀ (E : (Fin 3 ⊕ Bool) → ℝ → List Space → L²c) {A₀ A₁ W₁ X off base rhs : ℝ},
    0 < A₀ → 0 ≤ A₁ → 0 ≤ W₁ → 3 ≤ X → C ≤ X → 0 ≤ off → 0 ≤ base → 0 ≤ rhs →
    off*base ≤ rhs → (2:ℝ)^n ≤ X → (3:ℝ)^(n+2) ≤ X →
    A₀ ≤ X → A₁ ≤ X*off → W₁ ≤ X →
    (∀ j, ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n → (E j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A j t)) ∧
      HasSpatialWeakDerivativesTo n (E j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E j t) k ≤ A₀) ∧
      (∀ k ≤ n, spatialWordMaximum (E j t) k ≤ A₁)) →
    (∀ i (I : List (Fin 3)), I.length ≤ n → w i (I.map axis) ≤ W₁) →
    (∀ (I : List (Fin 3)), I.length ≤ b → ‖F (I.map axis)‖ ≤ X*base ∧ ‖Z (I.map axis)‖ ≤ X*base ∧
      ∀ i, ‖Q i (I.map axis)‖ ≤ X*base) →
    (∀ (I : List (Fin 3)), I.length ≤ n → ‖F (I.map axis)‖ ≤ X*rhs ∧ ‖Z (I.map axis)‖ ≤ X*rhs ∧
      ∀ i, ‖Q i (I.map axis)‖ ≤ X*rhs ∧ ‖U i (I.map axis)‖ ≤ X*rhs) →
    ∃ S : List Space → TimeL2 T L²c,
      S [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n S ∧
      ∀ (I : List (Fin 3)), I.length ≤ n → ‖S (I.map axis)‖ ≤ X^7*rhs := by
  obtain ⟨C,hC,hProduct⟩ := exists_weightedMaterialMass_timeJets_of_tame_products
  refine ⟨C,hC,?_⟩
  intro T a R hT b n hb hbn c f f' v J u Y hc hCne hv F Z Q U B r hF hZ hQ hU
    τ μ V g γ p q z₀ e d bsource hV hF₀ hZ₀ hQ₀ hU₀ hB₀ hr he hd hEq
    A W hAs hMA hW s w hs hAword hWword hAm E A₀ A₁ W₁ X off base rhs
    hA₀ hA₁ hW₁ hX hCX hoff hbase hrhs hOffBase hpow₂ hpow₃ hA₀cap hA₁cap hW₁cap hE hWcap
    hField₀ hField₁
  classical
  let I := Ioo (0:ℝ) T
  let O : Set SpaceTime := I ×ˢ (univ : Set Space)
  let clip {K : Type} (a : K) (F : SpaceTime → K) (z : SpaceTime) :=
    if z.1 ∈ I then F z else a
  let c' := clip 1 c
  let v' := clip 0 v
  let γ' := clip 0 γ
  let A' (j : Fin 3 ⊕ Bool) (t : ℝ) (x : Space) : ℂ :=
    match j with
    | .inl i => (-((c' (t,x))⁻¹)*spatialGradient c' (t,x) i:ℝ)
    | .inr false => ((c' (t,x))⁻¹-1:ℝ)
    | .inr true => (⟪v' (t,x),g (t,x)⟫_ℝ+γ' (t,x):ℝ)
  have hI : IsOpen I := isOpen_Ioo
  have hTime : ∀ᵐ t ∂τ, t ∈ I := ae_timeInterior T
  have hGrad (t : ℝ) (ht : t ∈ I) (x : Space) : spatialGradient c' (t,x) = spatialGradient c (t,x) := by
    have hNear : c' =ᶠ[𝓝 (t,x)] c := by
      filter_upwards [(hI.preimage continuous_fst).mem_nhds (show (t,x) ∈ Prod.fst ⁻¹' I from ht)]
        with z hz
      change z.1 ∈ I at hz
      simp only [c',clip,if_pos hz]
    unfold spatialGradient
    rw [hNear.fderiv_eq]
  have hAin (j : Fin 3 ⊕ Bool) (t : ℝ) (ht : t ∈ I) : A' j t = A j t := by
    funext x
    cases j with
    | inl i => simp only [A',A,hGrad t ht,c',clip,if_pos ht]
    | inr j => cases j <;> simp only [A',A,c',v',γ',clip,if_pos ht]
  have hAout (j : Fin 3 ⊕ Bool) (t : ℝ) (ht : t ∉ I) : A' j t = 0 := by
    have hGrad₀ (x : Space) : spatialGradient c' (t,x) = 0 :=
      spatialGradient_eq_zero_of_constant_slice (k := (1:ℝ)) fun y => by simp only [c',clip,if_neg ht]
    funext x
    cases j with
    | inl i => simp [A',hGrad₀]
    | inr j => cases j <;> simp [A',c',v',γ',clip,ht]
  have hAs' (j : Fin 3 ⊕ Bool) (t : ℝ) : ContDiff ℝ ∞ (A' j t) := by
    by_cases ht : t ∈ I
    · rw [hAin j t ht]
      exact hAs j t ht
    · rw [hAout j t ht]
      exact contDiff_const
  have hMA' (j : Fin 3 ⊕ Bool) (t : ℝ) : MemLp (A' j t) ⊤ (volume : Measure Space) := by
    by_cases ht : t ∈ I
    · rw [hAin j t ht]
      exact hMA j t ht
    · rw [hAout j t ht]
      exact MemLp.zero
  have hSup (j : Fin 3 ⊕ Bool) (t : ℝ) (l : List Space) (x : Space) :
      ‖orderedDerivative l (A' j t) x‖ ≤ s j l := by
    by_cases ht : t ∈ I
    · rw [hAin j t ht]
      exact hAword j t l x ht
    · rw [hAout j t ht]
      change ‖orderedDerivative l (fun _ : Space => (0:ℂ)) x‖ ≤ s j l
      simpa only [orderedDerivative_zero,Pi.zero_apply,norm_zero] using hs j l
  have hMeas (j : Fin 3 ⊕ Bool) (l : List Space) :
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (A' j z.1) z.2) μ := by
    have hInterior : ∀ᵐ z ∂μ, z ∈ O :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (hI.prod isOpen_univ).measurableSet).2
        (hTime.mono fun t ht => Eventually.of_forall fun x => ⟨ht,mem_univ x⟩)
    exact (hAm j l).congr (hInterior.mono fun z hz =>
      congrArg (fun A => orderedDerivative l A z.2) (hAin j z.1 hz.1).symm)
  have hWeightMeas (i : Fin 3) (l : List Space) :
      AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (W i) z.2) μ := by
    have h := contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ l (hW i).1.contDiffOn)
    exact (h.continuous.comp continuous_snd).aestronglyMeasurable
  have hE' (j : Fin 3 ⊕ Bool) : ∀ᵐ t ∂τ,
      (∀ l : List Space, l.length ≤ n → (E j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (A' j t)) ∧
      HasSpatialWeakDerivativesTo n (E j t) ∧
      (∀ k ≤ b, spatialWordMaximum (E j t) k ≤ A₀) ∧
      (∀ k ≤ n, spatialWordMaximum (E j t) k ≤ A₁) := by
    filter_upwards [hE j,hTime] with t h ht
    rw [hAin j t ht]
    exact h
  have hrOrig := Y.materialMassResidual_on_slab_ae_eq (a := a) (R := R) (f := f) (u := u) hc hCne hv
    (Z []) B r hV hZ₀ hB₀ hr he hd hEq
  have hr' : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, r t x =
      (((c' (t,x))⁻¹*conjugatingWeight a R x*f (t,x)-⟪g (t,x),u (t,x)⟫_ℝ-
        ⟪g (t,x),q (t,x)⟫_ℝ-((c' (t,x))⁻¹)*⟪spatialGradient c' (t,x),q (t,x)⟫_ℝ+
        (⟪v' (t,x),g (t,x)⟫_ℝ+γ' (t,x))*z₀ (t,x)):ℝ) := by
    filter_upwards [hrOrig,hTime] with t h ht
    refine h.mono fun x hx => ?_
    simpa only [hGrad t ht,c',v',γ',clip,if_pos ht] using hx
  let H (j : Fin 3 ⊕ Bool) : List Space → TimeL2 T L²c :=
    match j with
    | .inl i => Q i
    | .inr false => F
    | .inr true => Z
  have hH₀ (j : Fin 3 ⊕ Bool) (l : List (Fin 3)) (hl : l.length ≤ b) : ‖H j (l.map axis)‖ ≤ X*base := by
    rcases j with i | j
    · exact (hField₀ l hl).2.2 i
    · cases j
      · exact (hField₀ l hl).1
      · exact (hField₀ l hl).2.1
  have hH₁ (j : Fin 3 ⊕ Bool) (l : List (Fin 3)) (hl : l.length ≤ n) : ‖H j (l.map axis)‖ ≤ X*rhs := by
    rcases j with i | j
    · exact ((hField₁ l hl).2.2 i).1
    · cases j
      · exact (hField₁ l hl).1
      · exact (hField₁ l hl).2.1
  have hX₁ := (by norm_num : (1:ℝ) ≤ 3).trans hX
  have hX₀ := zero_le_one.trans hX₁
  have hX₂ := (by norm_num : (2:ℝ) ≤ 3).trans hX
  have hThree (k : ℕ) (hk : k ≤ n+2) : (3:ℝ)^k ≤ X :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans hpow₃
  have hWord₀ (j : Fin 3 ⊕ Bool) : ‖timeSpatialWordControl (H j) b‖ ≤ X^2*base := by
    have h := norm_timeSpatialWordControl_le_of_wordNorm (H j) b (mul_nonneg hX₀ hbase)
      (fun k hk l => hH₀ j (List.ofFn l) (by simpa only [List.length_ofFn] using hk))
    refine h.trans ?_
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hThree (b+1) (by omega)) (mul_nonneg hX₀ hbase)
  have hWord₁ (j : Fin 3 ⊕ Bool) : ‖timeSpatialWordControl (H j) n‖ ≤ X^2*rhs := by
    have h := norm_timeSpatialWordControl_le_of_wordNorm (H j) n (mul_nonneg hX₀ hrhs)
      (fun k hk l => hH₁ j (List.ofFn l) (by simpa only [List.length_ofFn] using hk))
    refine h.trans ?_
    rw [pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_right (hThree (n+1) (by omega)) (mul_nonneg hX₀ hrhs)
  have hSum (i : Fin 3) (l : List (Fin 3)) (hl : l.length ≤ n) : ‖(Q i+U i) (l.map axis)‖ ≤ X^2*rhs := by
    obtain ⟨hQi,hUi⟩ := (hField₁ l hl).2.2 i
    change ‖Q i (l.map axis)+U i (l.map axis)‖ ≤ _
    calc
      _ ≤ X*rhs+X*rhs := (norm_add_le _ _).trans (add_le_add hQi hUi)
      _ = 2*(X*rhs) := by ring
      _ ≤ X^2*rhs := by
        rw [pow_two,mul_assoc]
        exact mul_le_mul_of_nonneg_right hX₂ (by positivity)
  have hRhsPow : 0 ≤ X^2*rhs := by positivity
  obtain ⟨S,hS₀,hS,hNorm⟩ := hProduct b n hb hbn a R c' γ' f v' u q z₀ r hr'
    F Z Q U hF hZ hQ hU hF₀ hZ₀ hQ₀ hU₀ hAs' (fun i _ => (hW i).1) hMA' (fun i _ => (hW i).2)
    s w hSup (fun i _ => hWword i) hMeas hWeightMeas
    E hA₀ hA₁ hW₁ hRhsPow hE' hWord₀ hWord₁ hWcap hSum
  refine ⟨S,hS₀,hS,?_⟩
  intro l hl
  exact (hNorm l hl).trans (by
    have h₂ : (2:ℝ)^l.length ≤ X :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl).trans hpow₂
    have h₃ : (3:ℝ)^(l.length+2) ≤ X := hThree _ (by omega)
    have hA₁term : A₁*(X^2*base) ≤ X^3*rhs := calc
      _ ≤ (X*off)*(X^2*base) := mul_le_mul_of_nonneg_right hA₁cap (by positivity)
      _ = X^3*(off*base) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hOffBase (by positivity)
    have hA₀term : A₀*(X^2*rhs) ≤ X^3*rhs :=
      (mul_le_mul_of_nonneg_right hA₀cap (by positivity)).trans_eq (by ring)
    have hTame : A₁*(X^2*base)+A₀*(X^2*rhs) ≤ X^4*rhs := calc
      _ ≤ X^3*rhs+X^3*rhs := add_le_add hA₁term hA₀term
      _ = 2*(X^3*rhs) := by ring
      _ ≤ X*(X^3*rhs) := mul_le_mul_of_nonneg_right hX₂ (by positivity)
      _ = _ := by ring
    have hTerm : (2:ℝ)^l.length*C*(A₁*(X^2*base)+A₀*(X^2*rhs)) ≤ X^6*rhs := calc
      _ ≤ (X*X)*(X^4*rhs) := mul_le_mul (mul_le_mul h₂ hCX hC.le hX₀) hTame (by positivity) (by positivity)
      _ = _ := by ring
    have hWeight : ((2:ℝ)^l.length*(3:ℝ)^(l.length+2))*(W₁*(X^2*rhs)) ≤ X^5*rhs := calc
      _ ≤ (X*X)*(X*(X^2*rhs)) := mul_le_mul (mul_le_mul h₂ h₃ (by positivity) hX₀)
        (mul_le_mul_of_nonneg_right hW₁cap (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
    have hXsix : X ≤ X^6 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hX₁ (by decide : (1:ℕ) ≤ 6))
    have hFbound : ‖F (l.map axis)‖ ≤ X^6*rhs :=
      (hField₁ l hl).1.trans (mul_le_mul_of_nonneg_right hXsix hrhs)
    calc
      _ ≤ X^6*rhs+X^6*rhs+X^6*rhs := add_le_add (add_le_add hFbound hTerm)
        (hWeight.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX₁ (by decide : (5:ℕ) ≤ 6)) hrhs))
      _ = 3*(X^6*rhs) := by ring
      _ ≤ X*(X^6*rhs) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = _ := by ring)

end ChaplyginBlowup.Acoustic
