import ChaplyginBlowup.AcousticDriveClosedSlabBackground
import ChaplyginBlowup.AcousticFiniteGraphResiduals
import ChaplyginBlowup.AcousticFiniteMaterialMassRemainderC1
import ChaplyginBlowup.ClampedCoefficientTime

/-! The coefficients in the finite slice products only use the closed slab.
The open-slab residuals continue to use the original acoustic solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev
local notation "L²c" => Sobolev.SpatialL2

theorem AcousticDriveSolution.momentumResidual_ae_eq_of_finiteClampedSlices
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f F)
    (hv : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (fun x : Space => v (t,x)))
    (J Q H : Fin 3 → TimeL2 T L²c) :
    let τ := timeMeasure T
    let V (t : ℝ) (j : Fin 3) (x : Space) := (v (projIcc 0 T hT.le t,x) j:ℂ)
    ∀ (hV : ∀ t (i j : Fin 3), MemLp (partialCoeff (axis i) (V t j)) ⊤ (volume : Measure Space)),
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), J i t x = (Y.source.q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i t x = (Y.state.q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, H i t = J i t-∑ j, scalarCoefficientL2 (hV t i j) (Q j t)) →
    ∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), H i t x =
      (((Y.source.q (t,x)-(velocityJacobian v (t,x)).adjoint (Y.state.q (t,x))) i:ℝ):ℂ) := by
  intro τ V hV hJ hQ hH i
  let v' := v ∘ clampTime hT.le
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (x : Space) : v' (t,x) = v (t,x) :=
    congrArg v (clampTime_eq_of_mem hT.le (z := (t,x)) (Ioo_subset_Icc_self ht))
  have hs (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : (fun x : Space => v' (t,x)) = fun x => v (t,x) :=
    funext (he t ht)
  let Y' := Y.congr_background_on_openSlab (c' := c) (v' := v') (fun _ _ _ => rfl)
    (fun t ht x => (he t ht x).symm)
  have hState : Y'.state = Y.state := rfl
  have hSrc : Y'.source = Y.source := rfl
  have hv' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : Differentiable ℝ (fun x : Space => v' (t,x)) := by
    rw [hs t ht]
    exact hv t ht
  have h := Y'.momentumResidual_ae_eq_of_finiteSlices hv' J Q H hV hJ hQ hH i
  filter_upwards [h,ae_timeInterior T] with t ht hTime
  exact ht.mono fun x hx => by simpa only [hState,hSrc,velocityJacobian,hs t hTime] using hx

set_option maxHeartbeats 13000000 in
theorem AcousticDriveSolution.finiteMaterialMassResidual_on_slab_ae_eq_of_clampedSlices
    {T a R : ℝ} {hT : 0 < T} {c f f' : SpaceTime → ℝ} {v K u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f' K)
    (hc : ContDiffOn ℝ 1 c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hC : ∀ z ∈ (Ioo 0 T ×ˢ (univ : Set Space)), c z ≠ 0)
    (hv : ∀ t ∈ Ioo 0 T, Differentiable ℝ (fun x : Space => v (t,x)))
    (Z B r : TimeL2 T L²c) :
    let τ := timeMeasure T
    let V (t : ℝ) (j : Fin 3) (x : Space) := (v (projIcc 0 T hT.le t,x) j : ℂ)
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let p := Y.state.p
    let q := Y.state.q
    let e (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let δ (z : SpaceTime) :=
      weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    let z₀ (z : SpaceTime) := c z*p z
    let b (z : SpaceTime) := c z*e z+timePartial c z*p z-
      ⟪spatialGradient c z,vectorFlux (c z) (v z) (q z) (p z)⟫
    ∀ (hV : ∀ t j, MemLp (partialCoeff (axis j) (V t j)) ⊤ (volume : Measure Space)),
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Z t x = (z₀ (t,x):ℂ)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B t x = (b (t,x):ℂ)) →
    (∀ᵐ t ∂τ, r t = B t-∑ i, scalarCoefficientL2 (hV t i) (Z t)) →
    MemLp e 2 (slabVolume T) → MemLp δ 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v z) (q z) (p z)) δ →
    let F (z : SpaceTime) := (c z)⁻¹*conjugatingWeight a R z.2*f z-
      ⟪g z,u z⟫-⟪g z,q z⟫-(c z)⁻¹*⟪spatialGradient c z,q z⟫+
      (⟪v z,g z⟫+γ z)*z₀ z
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), r t x = (F (t,x):ℂ) := by
  intro τ V g γ p q e δ z₀ b hV hZ hB hr he hδ hEq F
  let v' := v ∘ clampTime hT.le
  have hVel (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (x : Space) : v' (t,x) = v (t,x) :=
    congrArg v (clampTime_eq_of_mem hT.le (z := (t,x)) (Ioo_subset_Icc_self ht))
  let Y' := Y.congr_background_on_openSlab (c' := c) (v' := v') (fun _ _ _ => rfl)
    (fun t ht x => (hVel t ht x).symm)
  have hState : Y'.state = Y.state := rfl
  have hSrc : Y'.source = Y.source := rfl
  have hv' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) : Differentiable ℝ (fun x : Space => v' (t,x)) := by
    rw [funext (hVel t ht)]
    exact hv t ht
  let γ' (z : SpaceTime) := spatialDivergence v' z-materialDerivative v' c z/c z
  let e' (z : SpaceTime) := Y'.source.p z+2*γ' z*p z
  let δ' (z : SpaceTime) := weightedScalarBase a R c f u z+weightedScalarOperator a R c γ' v' z (p z,q z)
  let b' (z : SpaceTime) := c z*e' z+timePartial c z*p z-
      ⟪spatialGradient c z,vectorFlux (c z) (v' z) (q z) (p z)⟫
  have hγ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (x : Space) : γ' (t,x) = γ (t,x) := by
    simp only [γ',γ,spatialDivergence,materialDerivative,hVel t ht]
  have he' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (x : Space) : e' (t,x) = e (t,x) := by
    simp only [e',e,hSrc,hγ t ht]
  have hδ' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (x : Space) : δ' (t,x) = δ (t,x) := by
    simp only [δ',δ,weightedScalarOperator,hγ t ht,hVel t ht]
  have hOn : ∀ᵐ z ∂slabVolume T, z.1 ∈ Ioo (0:ℝ) T := by
    rw [slabVolume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)
  have hE : MemLp e' 2 (slabVolume T) := he.ae_eq (hOn.mono fun z hz => (he' z.1 hz z.2).symm)
  have hD : MemLp δ' 2 (slabVolume T) := hδ.ae_eq (hOn.mono fun z hz => (hδ' z.1 hz z.2).symm)
  have hEq' : WeakBalanceOn (Ioo 0 T) p (fun z => vectorFlux (c z) (v' z) (q z) (p z)) δ' := by
    apply hEq.congr_time (fun _ _ => rfl)
    · intro z hz
      change vectorFlux (c z) (v z) (q z) (p z) = vectorFlux (c z) (v' z) (q z) (p z)
      rw [show v' z = v z from hVel z.1 hz z.2]
    · intro z hz
      exact (hδ' z.1 hz z.2).symm
  have hB' : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B t x = (b' (t,x):ℂ) := by
    filter_upwards [hB,ae_timeInterior T] with t ht hTime
    exact ht.mono fun x hx => by simpa only [b,b',he' t hTime,hVel t hTime] using hx
  have h := Y'.finiteMaterialMassResidual_on_slab_ae_eq_contDiffOne (a := a) (R := R) (f := f) (u := u)
    hc hC hv' Z B r hV hZ hB' hr hE hD hEq'
  filter_upwards [h,ae_timeInterior T] with t ht hTime
  refine ht.mono fun x hx => ?_
  let z : SpaceTime := (t,x)
  rw [hState] at hx
  change r t x = (((c z)⁻¹*conjugatingWeight a R x*f z-
    ⟪g z,u z⟫-⟪g z,q z⟫-(c z)⁻¹*⟪spatialGradient c z,q z⟫+
    (⟪v' z,g z⟫+γ' z)*z₀ z : ℝ):ℂ) at hx
  simpa only [F,z,hVel t hTime,hγ t hTime] using hx

end ChaplyginBlowup.Acoustic
