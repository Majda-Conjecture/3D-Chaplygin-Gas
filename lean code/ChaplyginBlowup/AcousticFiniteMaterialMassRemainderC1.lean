import ChaplyginBlowup.AcousticFiniteMaterialMassRemainder

/-! Read the actual scalar mass remainder without a globally temperate
coefficient. Its finite L² product identity suffices for the paper's
pointwise formula and subsequent tame estimates. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz Sobolev

set_option maxHeartbeats 6500000 in
theorem AcousticDriveSolution.weightedMassRemainder_ae_contDiffOne {T a R : ℝ} {hT : 0 < T}
    {c f F : SpaceTime → ℝ} {v K u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v F K)
    (hc : ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hC : ∀ z ∈ (Ioo 0 T ×ˢ (univ : Set Space)), c z ≠ 0) :
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let χ := conjugatingWeight a R
    let p := Y.state.p
    let q := Y.state.q
    let A (z : SpaceTime) := vectorFlux (c z) (v z) (q z) (p z)
    let b (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let d (z : SpaceTime) := weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    MemLp b 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p A d →
    (fun z => c z*b z+timePartial c z*p z-⟪spatialGradient c z,A z⟫-
        spatialDivergence v z*(c z*p z)) =ᵐ[slabVolume T]
      (fun z => (c z)⁻¹*χ z.2*f z-⟪g z,u z⟫-⟪g z,q z⟫-
        (c z)⁻¹*⟪spatialGradient c z,q z⟫+(⟪v z,g z⟫+γ z)*(c z*p z)) := by
  intro γ g χ p q A b d hB hD hEq
  let O := Ioo 0 T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hBr : MemLp b 2 ((volume : Measure SpaceTime).restrict O) := hB
  have hDr : MemLp d 2 ((volume : Measure SpaceTime).restrict O) := hD
  have hBOn : LocallyIntegrableOn b O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hBr.locallyIntegrable (by norm_num))
  have hDOn : LocallyIntegrableOn d O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hDr.locallyIntegrable (by norm_num))
  have hEq' : b =ᵐ[slabVolume T] d :=
    WeakBalanceOn.source_ae_eq isOpen_Ioo hBOn hDOn Y.mass_equation hEq
  have hMem : ∀ᵐ z ∂slabVolume T, z ∈ O := ae_restrict_mem hO.measurableSet
  filter_upwards [hEq',hMem] with z hz hZ
  have hcz := (hc.contDiffAt (hO.mem_nhds hZ)).differentiableAt one_ne_zero
  rw [hz]
  exact weightedAcoustic_massMaterialRemainder_eq a R hcz (hC z hZ) rfl (p z) (q z)

set_option maxHeartbeats 10000000 in
theorem AcousticDriveSolution.finiteMaterialMassResidual_on_slab_ae_eq_contDiffOne
    {T a R : ℝ} {hT : 0 < T} {c f f' : SpaceTime → ℝ} {v K u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' K)
    (hc : ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hC : ∀ z ∈ (Ioo 0 T ×ˢ (univ : Set Space)), c z ≠ 0)
    (hv : ∀ t ∈ Ioo 0 T, Differentiable ℝ (fun x : Space => v (t,x)))
    (Z B r : TimeL2 T Sobolev.SpatialL2) :
    let τ := timeMeasure T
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
    ∀ (hV : ∀ t j, MemLp (partialCoeff (axis j) (V t j)) ⊤ (volume : Measure Space)),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z t x = (z₀ (t,x):ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B t x = (b (t,x):ℂ)) →
    (∀ᵐ t ∂τ, r t = B t-∑ i, scalarCoefficientL2 (hV t i) (Z t)) →
    MemLp e 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) d →
    let F (z : SpaceTime) := (c z)⁻¹*conjugatingWeight a R z.2*f z-
      ⟪g z,u z⟫-⟪g z,q z⟫-(c z)⁻¹*⟪spatialGradient c z,q z⟫+
      (⟪v z,g z⟫+γ z)*z₀ z
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x = (F (t,x):ℂ) := by
  intro τ V g γ p q e d z₀ b hV hZ hB hr he hd hEq F
  have hR : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space),
      r t x = (b (t,x):ℂ)-∑ i, partialCoeff (axis i) (V t i) x*(z₀ (t,x):ℂ) := by
    filter_upwards [hZ,hB,hr] with t ht hB he
    let Q (i : Fin 3) := scalarCoefficientL2 (hV t i) (Z t)
    have h (i : Fin 3) := scalarCoefficientL2_ae (hV t i) (Z t)
    rw [show r t = B t-∑ i, Q i from he]
    filter_upwards [ht,hB,Lp.coeFn_sub (B t) (∑ i, Q i),
      Lp.coeFn_fun_finsetSum Finset.univ Q,ae_all_iff.mpr h] with x hz hb hs hsum hq
    change (B t-∑ i, Q i) x = B t x-(∑ i, Q i) x at hs
    rw [hs,hb,hsum]
    exact congrArg (fun y : ℂ => (b (t,x):ℂ)-y) (Finset.sum_congr rfl fun i _ => by
      change scalarCoefficientL2 (hV t i) (Z t) x = _
      rw [hq i,hz])
  have hM := Y.weightedMassRemainder_ae_contDiffOne (a := a) (R := R) (f := f) (u := u) hc hC he hd hEq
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
