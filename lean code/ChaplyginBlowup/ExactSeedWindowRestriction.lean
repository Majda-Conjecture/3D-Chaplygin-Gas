import ChaplyginBlowup.SolvesOnTimeRestriction
import ChaplyginBlowup.OuterSeedExactRadialFromSelectedProfile

/-! Keep the same exact solution and spatial radial envelope on a
shorter positive time window. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup

namespace Seed

/-- The fourth radial norm keeps its actual time factor, which decreases
on restriction. The first radial norm and envelope are unchanged. -/
theorem SeedSpatialRadialEnvelope.restrict_time {T S : ℝ} {budget : ℝ≥0∞} {f : Flow}
    (radial : SeedSpatialRadialEnvelope T budget f) (hST : S ≤ T) :
    SeedSpatialRadialEnvelope S budget f := by
  obtain ⟨B,meas,anti,non,integ,moments,gradients⟩ := radial
  refine ⟨B,meas,anti,non,integ,?_,fun t => gradients ⟨t,Icc_subset_Icc_right hST t.property⟩⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hST) (by norm_num : (0:ℝ) ≤ 3/4))
    (bot_le : (0:ℝ≥0∞) ≤ _))).trans moments

end Seed
end ChaplyginBlowup
