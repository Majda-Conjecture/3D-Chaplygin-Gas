import ChaplyginBlowup.NewtonianWeakPotential
import ChaplyginBlowup.VectorPotential
import Mathlib.Analysis.InnerProductSpace.Laplacian

/- The coordinate Laplacian computation adapts OpenAI, NavierStokesAndEuler,
Euler/MeanHarmonicLaplacian.lean at f9e8bc5b38b6e212696e8a30e3e91517af887bbd,
under Apache-2.0. See ThirdParty/OpenAI-LICENSE.txt. -/
noncomputable section
open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff Laplacian Convolution
namespace ChaplyginBlowup.Newtonian
open Helmholtz VectorPotential

def coordinateTest (φ : ScalarTest) (i : Fin 3) : ScalarTest :=
  ⟨partialDerivative φ i, contDiff_partialDerivative φ φ.contDiff i,
    φ.hasCompactSupport.fderiv_apply ℝ (axis i), fun _ _ => trivial⟩

theorem inner_axis (v : Space) (i : Fin 3) : ⟪v,axis i⟫ = v i := by
  change ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ = _
  simp [EuclideanSpace.inner_single_right]

theorem coord_eq_grad (φ : ScalarTest) (i : Fin 3) (x : Space) :
    coordinateTest φ i x = gradient φ x i := by
  change fderiv ℝ (φ : Space → ℝ) x (axis i) = _
  rw [← inner_gradient_left, inner_axis]

theorem laplacian_eq_coordinate_sum (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space) :
    Δ f x = ∑ i : Fin 3, partialDerivative (partialDerivative f i) i x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, partialDerivative]
  change _ = fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem shifted_weak_derivative (φ : ScalarTest) (e x : Space) :
    (∫ y, potential y * fderiv ℝ (φ : Space → ℝ) (x-y) e) =
    ∫ y, ⟪field y,e⟫ * φ (x-y) := by
  have h (y : Space) : fderiv ℝ (reflected φ x) y e = -fderiv ℝ (φ : Space → ℝ) (x-y) e := by
    rw [← inner_gradient_left, reflected_gradient, inner_neg_left, inner_gradient_left]
  simpa only [h, mul_neg, integral_neg, reflected_apply, neg_inj] using weak_first_derivative (reflected φ x) e

def poisson (φ : ScalarTest) : Space → ℝ :=
  potential ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (φ : Space → ℝ)

theorem poisson_smooth (φ : ScalarTest) : ContDiff ℝ ∞ (poisson φ) :=
  φ.hasCompactSupport.contDiff_convolution_right _ potential_locally_integrable φ.contDiff

theorem poisson_partial (φ : ScalarTest) (i : Fin 3) :
    partialDerivative (poisson φ) i = poisson (coordinateTest φ i) := by
  funext x
  let L := ContinuousLinearMap.mul ℝ ℝ
  change fderiv ℝ (potential ⋆[L, volume] (φ : Space → ℝ)) x (axis i) = _
  rw [(φ.hasCompactSupport.hasFDerivAt_convolution_right L potential_locally_integrable
    (φ.contDiff.of_le (by simp)) x).fderiv, convolution_precompR_apply L potential_locally_integrable
      (φ.hasCompactSupport.fderiv ℝ) (φ.contDiff.continuous_fderiv (by simp))]
  rfl

theorem poisson_laplacian (φ : ScalarTest) (x : Space) : Δ (poisson φ) x = φ x := by
  let term (i : Fin 3) (y : Space) := ⟪field y,axis i⟫ * coordinateTest φ i (x-y)
  have hterm (i : Fin 3) : Integrable (term i) := by
    let B := (ContinuousLinearMap.mul ℝ ℝ).comp (innerSL ℝ (axis i))
    have h := (coordinateTest φ i).hasCompactSupport.convolutionExists_right B field_locally_integrable
      (coordinateTest φ i).continuous x
    change Integrable (fun y => ⟪axis i,field y⟫ * coordinateTest φ i (x-y)) at h
    simpa only [term, real_inner_comm (axis i)] using h
  calc
    _ = ∑ i : Fin 3, partialDerivative (partialDerivative (poisson φ) i) i x :=
      laplacian_eq_coordinate_sum _ (poisson_smooth φ) _
    _ = ∑ i : Fin 3, ∫ y, term i y := by
      apply Finset.sum_congr rfl
      intro i _
      rw [poisson_partial, poisson_partial]
      exact shifted_weak_derivative (coordinateTest φ i) (axis i) x
    _ = ∫ y, ∑ i : Fin 3, term i y := (integral_finsetSum _ (fun i _ => hterm i)).symm
    _ = potentialOf (gradient φ) x := by
      apply integral_congr_ae
      filter_upwards with y
      change (∑ i : Fin 3, ⟪field y,axis i⟫ * coordinateTest φ i (x-y)) =
        ⟪field y,gradient φ (x-y)⟫
      simp only [inner_axis, coord_eq_grad]
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      change field y i * gradient φ (x-y) i = gradient φ (x-y) i * field y i
      ring
    _ = _ := congrFun (reconstruct_test φ) x

end ChaplyginBlowup.Newtonian
