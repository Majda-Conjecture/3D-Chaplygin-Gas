import ChaplyginBlowup.ExactPacketSlowHessianRegularity
import ChaplyginBlowup.ExactPacketSlowHistoryCurvature
import ChaplyginBlowup.PhysicalGradientFrobenius

/-! The three-dimensional array norm of the same slow pressure Hessian. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed

theorem SlowPacketHistoryCurvature.spatial_hessian_array_bound
    {μ S seedTime absolute budget : ℝ} {f : Flow}
    (curvature : SlowPacketHistoryCurvature μ S seedTime absolute budget f)
    (τ : Icc (0:ℝ) S) (x : Space) :
    spatialMatrixFrobeniusNorm (slowPressureSpatialHessian μ f (τ,x)) ≤ 2*absolute := by
  obtain ⟨_K,_positive,_clock,bound⟩ := curvature
  exact (spatialMatrixFrobeniusNorm_le_two_opNorm _).trans (mul_le_mul_of_nonneg_left (bound τ x).1 zero_le_two)

end ChaplyginBlowup.Seed
