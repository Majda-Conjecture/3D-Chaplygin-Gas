import ChaplyginBlowup.AcousticMaterialResidualTimeBound
import ChaplyginBlowup.NewtonianPoisson
import ChaplyginBlowup.PhysicalMassProjection

/-! Identify the actual momentum residual in the finite-coefficient Bessel graph. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Sobolev Newtonian

local notation "L²c" => Sobolev.SpatialL2

set_option maxHeartbeats 9000000 in
private theorem timeL2_residual_ae_eq_of_spatial_products {ι : Type*} [Fintype ι] {T : ℝ}
    (a : ι → ℝ → Space → ℂ) (ha : ∀ i t, MemLp (a i t) ⊤ (volume : Measure Space))
    (B R : TimeL2 T L²c) (U : ι → TimeL2 T L²c)
    (b : SpaceTime → ℂ) (u : ι → SpaceTime → ℂ) :
    let τ := timeMeasure T
    (∀ᵐ t ∂τ, R t = B t-∑ i, scalarCoefficientL2 (ha i t) (U i t)) →
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), B t x = b (t,x)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U i t x = u i (t,x)) →
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), R t x = b (t,x)-∑ i, a i t x*u i (t,x) := by
  classical
  intro τ hR hB hU
  filter_upwards [hR,hB,ae_all_iff.mpr hU] with t hr hb hu
  let S (i : ι) := scalarCoefficientL2 (ha i t) (U i t)
  have hS (i : ι) : ∀ᵐ x ∂(volume : Measure Space), S i x = a i t x*u i (t,x) := by
    filter_upwards [scalarCoefficientL2_ae (ha i t) (U i t),hu i] with x hx hx'
    change S i x = a i t x*U i t x at hx
    rw [hx,hx']
  rw [hr]
  filter_upwards [Lp.coeFn_sub (B t) (∑ i, S i),Lp.coeFn_fun_finsetSum Finset.univ S,
    hb,ae_all_iff.mpr hS] with x hSub hSum hx hs
  change (B t-∑ i, S i) x = B t x-(∑ i, S i) x at hSub
  change (∑ i, S i) x = ∑ i, S i x at hSum
  rw [hSub,hSum,hx]
  exact congrArg (fun y : ℂ => b (t,x)-y) (Finset.sum_congr rfl fun i _ => hs i)

set_option maxHeartbeats 14000000 in
theorem AcousticDriveSolution.momentumResidual_ae_eq_of_finiteSlices
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f F)
    (hv : ∀ t ∈ Ioo (0:ℝ) T, Differentiable ℝ (fun x : Space => v (t,x)))
    (J Q H : Fin 3 → TimeL2 T L²c) :
    let τ := timeMeasure T
    let V (t : ℝ) (j : Fin 3) (x : Space) := (v (t,x) j:ℂ)
    ∀ (hV : ∀ t (i j : Fin 3), MemLp (partialCoeff (axis i) (V t j)) ⊤ (volume : Measure Space)),
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), J i t x = (Y.source.q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i t x = (Y.state.q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, H i t = J i t-∑ j, scalarCoefficientL2 (hV t i j) (Q j t)) →
    ∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), H i t x =
      (((Y.source.q (t,x)-(velocityJacobian v (t,x)).adjoint (Y.state.q (t,x))) i:ℝ):ℂ) := by
  intro τ V hV hJ hQ hH i
  have h := timeL2_residual_ae_eq_of_spatial_products
    (fun j t => partialCoeff (axis i) (V t j))
    (fun j t => hV t i j) (J i) (H i) Q (fun z => (Y.source.q z i:ℂ))
    (fun j z => (Y.state.q z j:ℂ)) (hH i) (hJ i) hQ
  filter_upwards [h,ae_timeInterior T] with t ht hTime
  filter_upwards [ht] with x hx
  have hPartial (j : Fin 3) :
      partialCoeff (axis i) (V t j) x = ((velocityJacobian v (t,x) (axis i)) j:ℂ) := by
    let L := Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
    have he := (L.hasFDerivAt.comp x ((hv t hTime x).hasFDerivAt)).fderiv
    change (fderiv ℝ (fun y => L (v (t,y))) x) (axis i) = L (fderiv ℝ (fun y => v (t,y)) x (axis i))
    exact congrArg (fun A : Space →L[ℝ] ℂ => A (axis i)) he
  let A := velocityJacobian v (t,x)
  let q := Y.state.q (t,x)
  have hAdj : (A.adjoint q) i = ∑ j : Fin 3, (A (axis i)) j*q j := by
    rw [← inner_axis (A.adjoint q) i,adjoint_inner_left,real_inner_comm]
    simp only [PiLp.inner_apply,Real.inner_apply,mul_comm]
  rw [hx]
  simp only [hPartial,← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub]
  change ((Y.source.q (t,x) i-∑ j : Fin 3, (A (axis i)) j*q j : ℝ):ℂ) = _
  rw [← hAdj]
  rfl

end ChaplyginBlowup.Acoustic
