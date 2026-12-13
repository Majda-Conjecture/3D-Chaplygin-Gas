import ChaplyginBlowup.SpatialGradientAssembly
import ChaplyginBlowup.SpatialMollifierRepresentative

/-! The compact spatial convolution of a test function represents
the actual L² mollifier on both the test and its gradient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions Convolution

namespace ChaplyginBlowup

open Acoustic Helmholtz Newtonian

/-- The same pure spatial kernel applied to a smooth compact scalar test. -/
def spatiallyMollifiedTest (n : ℕ) (φ : ScalarTest) : ScalarTest :=
  ⟨spatialConvolution (spatialSmoothingKernel n) φ,
    spatialConvolution_smooth (spatialSmoothingKernel_smooth n) (spatialSmoothingKernel_compact n)
      (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport),
    HasCompactSupport.convolution (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip
      φ.hasCompactSupport (spatialSmoothingKernel_compact n), fun _ _ => trivial⟩

theorem spatialTestL2_spatiallyMollifiedTest (n : ℕ) (φ : ScalarTest) :
    spatialTestL2 (spatiallyMollifiedTest n φ) = spatialMollifier n (spatialTestL2 φ) := by
  apply Lp.ext
  filter_upwards [spatialTestL2_ae (spatiallyMollifiedTest n φ),
    spatialMollifier_ae_spatialConvolution n (spatialTestL2 φ)] with x hφ hJ
  rw [hφ,hJ]
  change spatialConvolution (spatialSmoothingKernel n) φ x =
    spatialConvolution (spatialSmoothingKernel n) (spatialTestL2 φ) x
  apply integral_congr_ae
  filter_upwards [spatialTestL2_ae φ] with y hy
  change spatialSmoothingKernel n (x-y) • φ y =
    spatialSmoothingKernel n (x-y) • spatialTestL2 φ y
  rw [hy]

theorem testGradient_spatiallyMollifiedTest (n : ℕ) (φ : ScalarTest) :
    testGradient volume (spatiallyMollifiedTest n φ) = spatialMollifier n (testGradient volume φ) := by
  rw [testGradient_eq_sum_spatialAxis,testGradient_eq_sum_spatialAxis,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hφ := spatialTestL2_hasWeakDerivative (axis i) φ
  have hJ := spatialTestL2_hasWeakDerivative (axis i) (spatiallyMollifiedTest n φ)
  rw [spatialTest_lineDeriv_axis_eq] at hφ
  rw [spatialTest_lineDeriv_axis_eq,spatialTestL2_spatiallyMollifiedTest] at hJ
  have he := (spatialMollifier_hasWeakDerivative n (axis i) (spatialTestL2 φ)).unique hJ
  rw [← he,spatialMollifierDerivative_eq_of_weakDerivative n hφ,
    spatialMollifier_map_commuting_translation n _ (spatialAxisInsert_translate i)]

end ChaplyginBlowup
