import ChaplyginBlowup.AcousticMaterialResidualTimeBound
import ChaplyginBlowup.NewtonianPoisson
import ChaplyginBlowup.PhysicalMassProjection

/-! The original momentum term in the weak material splitting is the
pressure gradient minus the transpose of the actual velocity Jacobian. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap InnerProductSpace TemperedDistribution
open scoped ContDiff ENNReal Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Sobolev Newtonian

local notation "Dℂ" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 15000000 in
theorem AcousticDriveSolution.momentumResidual_ae_eq
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v F : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f F)
    (hv : ∀ t : Icc (0:ℝ) T, Differentiable ℝ (fun x : Space => v (t,x)))
    (J Q H : Fin 3 → TimeL2 T Sobolev.SpatialL2) :
    let τ := timeMeasure T
    let V (t : Icc (0:ℝ) T) (j : Fin 3) (x : Space) := (v (t,x) j:ℂ)
    let s := projIcc 0 T hT.le
    (∀ t j, boundedSobolevCoefficient 1 (V t j)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), J i t x = (Y.source.q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), Q i t x = (Y.state.q (t,x) i:ℂ)) →
    (∀ i, ∀ᵐ t ∂τ, Dℂ (H i t) = Dℂ (J i t)-
      ∑ j, smulLeftCLM ℂ (partialCoeff (axis i) (V (s t) j)) (Dℂ (Q j t))) →
    ∀ i, ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), H i t x =
      (((Y.source.q (t,x)-(velocityJacobian v (t,x)).adjoint (Y.state.q (t,x))) i:ℝ):ℂ) := by
  intro τ V s hV hJ hQ hH i
  have h := timeL2_residual_ae_eq_of_spatial_distributions
    (fun j t => partialCoeff (axis i) (V (s t) j))
    (fun j t => hV (s t) j [i] (by simp)) (J i) (H i) Q (fun z => (Y.source.q z i:ℂ))
    (fun j z => (Y.state.q z j:ℂ)) (hH i) (hJ i) hQ
  filter_upwards [h,ae_timeInterior T] with t ht hTime
  let t₀ : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self hTime⟩
  have hs : s t = t₀ := projIcc_of_mem hT.le t₀.property
  filter_upwards [ht] with x hx
  have hPartial (j : Fin 3) :
      partialCoeff (axis i) (V (s t) j) x = ((velocityJacobian v (t,x) (axis i)) j:ℂ) := by
    rw [hs]
    let L := Complex.ofRealCLM.comp (EuclideanSpace.proj j : Space →L[ℝ] ℝ)
    have he := (L.hasFDerivAt.comp x ((hv t₀ x).hasFDerivAt)).fderiv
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
