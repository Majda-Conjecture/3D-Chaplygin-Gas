import ChaplyginBlowup.AcousticPredecessorScalarRemainder
import ChaplyginBlowup.PhysicalMassProjection

/-! Identify the actual scalar material residual with its weighted
forcing formula using the original coefficients on the physical slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap TemperedDistribution
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Sobolev

set_option maxHeartbeats 10000000 in
theorem AcousticDriveSolution.materialMassResidual_ae_eq_of_clampedSlices
    {T a R : ℝ} {hT : 0 < T} {c f f' : SpaceTime → ℝ} {v K u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' K)
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hC : ∀ z ∈ (Ioo 0 T ×ˢ (univ : Set Space)), c z ≠ 0)
    (hv : ∀ t ∈ Ioo 0 T, Differentiable ℝ (fun x : Space => v (t,x)))
    (Z B r : TimeL2 T Sobolev.SpatialL2) :
    let τ := timeMeasure T
    let L := Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2
    let I := Icc (0:ℝ) T
    let s := projIcc 0 T hT.le
    let V (t : I) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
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
    (∀ (t : I) j, boundedSobolevCoefficient 1 (V t j)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z t x = (z₀ (t,x):ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B t x = (b (t,x):ℂ)) →
    (∀ᵐ t ∂τ, L (r t) = L (B t)-
      ∑ i, smulLeftCLM ℂ (partialCoeff (axis i) (V (s t) i)) (L (Z t))) →
    MemLp e 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) d →
    let F (z : SpaceTime) := (c z)⁻¹*conjugatingWeight a R z.2*f z-
      ⟪g z,u z⟫-⟪g z,q z⟫-(c z)⁻¹*⟪spatialGradient c z,q z⟫+
      (⟪v z,g z⟫+γ z)*z₀ z
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x = (F (t,x):ℂ) := by
  intro τ L I s V g γ p q e d z₀ b hV hZ hB hr he hd hEq F
  have hr' : ∀ᵐ t ∂τ, L (r t) = L (B t)-
      ∑ i, smulLeftCLM ℂ (partialCoeff (axis i) (fun x => (v (t,x) i:ℂ))) (L (Z t)) := by
    filter_upwards [hr,ae_timeInterior T] with t ht htI
    let t₀ : I := ⟨t,Ioo_subset_Icc_self htI⟩
    have hs : s t = t₀ := projIcc_of_mem hT.le t₀.property
    simpa only [hs] using ht
  exact Y.materialMassResidual_on_slab_ae_eq (a := a) (R := R) (f := f) (u := u) hc hC hv
    Z B r (fun t ht i => hV ⟨t,Ioo_subset_Icc_self ht⟩ i) hZ hB hr' he hd hEq

end ChaplyginBlowup.Acoustic
