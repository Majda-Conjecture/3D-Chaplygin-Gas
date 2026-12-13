import ChaplyginBlowup.AcousticBesselProductTime
import ChaplyginBlowup.AcousticJacobiRegularTimeL2
import ChaplyginBlowup.AcousticWeakSourceIdentity

/-! In the ordinary Jacobi source the input called r subtracts the
divergence of the background times cp. The input H subtracts a row
of the background velocity derivatives times the acoustic gradient.
Both use the same physical weak product estimate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions

namespace ChaplyginBlowup.Sobolev

open TimeSobolev

set_option maxHeartbeats 6800000 in
/-- An equality of the spatial distributions identifies the same
time-L² residual pointwise almost everywhere. -/
theorem timeL2_residual_ae_eq_of_spatial_distributions {ι : Type*} [Fintype ι] {T : ℝ}
    (a : ι → ℝ → Space → ℂ)
    (ha : ∀ i t, (a i t).HasTemperateGrowth ∧ MemLp (a i t) ⊤ (volume : Measure Space))
    (B R : TimeL2 T SpatialL2) (U : ι → TimeL2 T SpatialL2)
    (b : ℝ × Space → ℂ) (u : ι → ℝ × Space → ℂ) :
    let τ := timeMeasure T
    let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    (∀ᵐ t ∂τ, L (R t) = L (B t)-∑ i, smulLeftCLM ℂ (a i t) (L (U i t))) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B t x = b (t,x)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i t x = u i (t,x)) →
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), R t x = b (t,x)-∑ i, a i t x*u i (t,x) := by
  classical
  intro τ L hR hB hU
  filter_upwards [hR,hB,ae_all_iff.mpr hU] with t hr hb hu
  let S (i : ι) := scalarCoefficientL2 (ha i t).2 (U i t)
  have hTerms : L (∑ i, S i) = ∑ i, smulLeftCLM ℂ (a i t) (L (U i t)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => scalarCoefficientL2_toDist (ha i t).1 (ha i t).2 (U i t)
  have hEq : R t = B t-∑ i, S i := by
    have hinj : Function.Injective L :=
      LinearMap.ker_eq_bot.mp (show L.ker = ⊥ from Lp.ker_toTemperedDistributionCLM_eq_bot)
    apply hinj
    rw [hr,map_sub,hTerms]
  have hS (i : ι) : ∀ᵐ x ∂(volume : Measure Space), S i x = a i t x*u i (t,x) := by
    filter_upwards [scalarCoefficientL2_ae (ha i t).2 (U i t),hu i] with x hx hx'
    change S i x = a i t x*U i t x at hx
    rw [hx,hx']
  rw [hEq]
  filter_upwards [Lp.coeFn_sub (B t) (∑ i, S i),Lp.coeFn_fun_finsetSum Finset.univ S,
    hb,ae_all_iff.mpr hS] with x hSub hSum hx hSx
  change (B t-∑ i, S i) x = B t x-(∑ i, S i) x at hSub
  change (∑ i, S i) x = ∑ i, S i x at hSum
  rw [hSub,hSum,hx]
  exact congrArg (fun y : ℂ => b (t,x)-y) (Finset.sum_congr rfl fun i _ => hSx i)

set_option maxHeartbeats 14000000 in
theorem exists_materialResidual_timeJets_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T : ℝ} (b n : ℕ), 5 ≤ b → b ≤ n →
    ∀ (v : ℝ → Fin 3 → Space → ℂ) (hv : ∀ t j, boundedSobolevCoefficient 1 (v t j))
      (hvSmooth : ∀ t j, ContDiff ℝ ∞ (v t j)) (d : Fin 3 → Fin 3)
      (A : Fin 3 → ℝ → List Space → SpatialL2)
      (U : Fin 3 → List Space → TimeL2 T SpatialL2)
      (F : List Space → TimeL2 T SpatialL2) (r : TimeL2 T SpatialL2),
    (∀ j, HasTimeL2SpatialWeakDerivativesTo n (U j)) → HasTimeL2SpatialWeakDerivativesTo n F →
    let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    (∀ᵐ t ∂timeMeasure T, L (r t) = L (F [] t)-
      ∑ j, smulLeftCLM ℂ (partialCoeff (axis (d j)) (v t j)) (L (U j [] t))) →
    ∀ (B : Fin 3 → List Space → ℝ),
      (∀ j t l x, ‖orderedDerivative l (partialCoeff (axis (d j)) (v t j)) x‖ ≤ B j l) →
      (∀ j l, AEStronglyMeasurable
        (fun z : ℝ × Space => orderedDerivative l (partialCoeff (axis (d j)) (v z.1 j)) z.2)
        ((timeMeasure T).prod (volume : Measure Space))) →
    ∀ {A₀ A₁ U₀ U₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
      (∀ j, ∀ᵐ t ∂timeMeasure T,
        (∀ l : List Space, l.length ≤ n+1 → (A j t l : Space → ℂ) =ᵐ[volume] orderedDerivative l (v t j)) ∧
        HasSpatialWeakDerivativesTo (n+1) (A j t) ∧
        (∀ k ≤ b, spatialWordMaximum (A j t) k ≤ A₀) ∧
        (∀ k ≤ n+1, spatialWordMaximum (A j t) k ≤ A₁)) →
      (∀ j, ‖timeSpatialWordControl (U j) b‖ ≤ U₀) →
      (∀ j, ‖timeSpatialWordControl (U j) n‖ ≤ U₁) →
    ∃ V : List Space → TimeL2 T SpatialL2,
      V [] = r ∧ HasTimeL2SpatialWeakDerivativesTo n V ∧
      ∀ I : List (Fin 3), I.length ≤ n →
        ‖V (I.map axis)‖ ≤ ‖F (I.map axis)‖+(2:ℝ)^I.length*K*(A₁*U₀+A₀*U₁) := by
  obtain ⟨K,hK,hMul⟩ := exists_complexShiftedCoefficient_timeJets_bound
  refine ⟨3*K,by positivity,?_⟩
  intro T b n hb hbn v hv hvSmooth d A U F r hU hF L hr B hB hMeas A₀ A₁ U₀ U₁ hA₀ hA₁ hA hU₀ hU₁
  have hEq (j : Fin 3) (t : ℝ) :
      spatialCoefficientJet [d j] (v t j) = partialCoeff (axis (d j)) (v t j) := rfl
  have hMem (j : Fin 3) (t : ℝ) :
      MemLp (spatialCoefficientJet [d j] (v t j)) ⊤ (volume : Measure Space) :=
    (hv t j [d j] (by simp)).2
  choose W hW₀ hW hWn using fun j : Fin 3 =>
    hMul (fun t => v t j) (fun t => hvSmooth t j) [d j] b n (n+1) hb hbn (Nat.le_succ _)
      (B j) (fun t => by simpa only [hEq] using hB j t)
      (by simpa only [hEq] using hMeas j) (hMem j) (A j) (U j) (hU j) hA₀ hA₁ (hA j)
  let S (l : List Space) := ∑ j,W j l
  let V := F-S
  have hS : HasTimeL2SpatialWeakDerivativesTo n S :=
    HasTimeL2SpatialWeakDerivativesTo.finsetSum Finset.univ W (fun j _ => hW j)
  refine ⟨V,?_,hF.sub hS,?_⟩
  · apply Lp.ext
    filter_upwards [hr,ae_all_iff.mpr hW₀,Lp.coeFn_fun_finsetSum Finset.univ (fun j => W j []),
      Lp.coeFn_sub (F []) (S [])] with t ht hwt hst hsub
    have hinj : Function.Injective L :=
      LinearMap.ker_eq_bot.mp (show L.ker = ⊥ from Lp.ker_toTemperedDistributionCLM_eq_bot)
    have hTerms : (∑ j,L (W j [] t)) =
        ∑ j, smulLeftCLM ℂ (partialCoeff (axis (d j)) (v t j)) (L (U j [] t)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hwt j,scalarCoefficientL2_toDist (hv t j [d j] (by simp)).1,hEq]
    apply hinj
    change L ((F []-S []) t) = L (r t)
    rw [show (F []-S []) t = F [] t-S [] t from hsub, map_sub,
      show S [] t = ∑ j,W j [] t from hst,map_sum,hTerms,ht]
  · intro I hI
    let D := (2:ℝ)^I.length*K*(A₁*U₀+A₀*U₁)
    have hEach (j : Fin 3) : ‖W j (I.map axis)‖ ≤ D := by
      have h := hWn j I hI (by simp only [List.length_cons,List.length_nil]; omega)
        (by simp only [List.length_cons,List.length_nil]; omega)
      exact h.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hU₀ j) hA₁)
          (mul_le_mul_of_nonneg_left (hU₁ j) hA₀.le)) (by positivity))
    have hS' : ‖S (I.map axis)‖ ≤ (2:ℝ)^I.length*(3*K)*(A₁*U₀+A₀*U₁) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hEach j).trans_eq ?_)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      dsimp only [D]
      ring
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hS')

end ChaplyginBlowup.Sobolev

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev
open scoped RealInnerProductSpace

set_option maxHeartbeats 10000000 in
theorem AcousticDriveSolution.materialMassResidual_ae_eq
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
    (∀ t j, boundedSobolevCoefficient 1 (V t j)) →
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
  have hR := timeL2_residual_ae_eq_of_spatial_distributions
    (fun i t => partialCoeff (axis i) (V t i)) (fun i t => hV t i [i] (by simp))
    B r (fun _ => Z) (fun z => (b z:ℂ)) (fun _ z => (z₀ z:ℂ)) hr hB (fun _ => hZ)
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
  rw [hx,hDiv,← Complex.ofReal_sub]
  exact congrArg (fun y : ℝ => (y:ℂ)) hmx

end ChaplyginBlowup.Acoustic
