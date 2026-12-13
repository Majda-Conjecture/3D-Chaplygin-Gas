import ChaplyginBlowup.PiolaSpatialTranslation

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 1300000 in
theorem spatialTranslate_compLpL_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : E →L[ℝ] F) (d : Space) (u : Lp E 2 (volume : Measure Space)) :
    translateSpatialL2 d (M.compLpL 2 (volume : Measure Space) u) =
      M.compLpL 2 (volume : Measure Space) (translateSpatialL2 d u) := by
  let L := M.compLpL 2 (volume : Measure Space)
  apply Lp.ext
  filter_upwards [translateSpatialL2_ae d (L u), M.coeFn_compLpL (translateSpatialL2 d u),
    translateSpatialL2_ae d u,(measurePreserving_add_left (volume : Measure Space) d).quasiMeasurePreserving.ae
      (M.coeFn_compLpL u)] with a h₁ h₂ h₃ h₄
  change (L u) (d + a) = M (u (d + a)) at h₄
  change (translateSpatialL2 d (L u)) a = (L (translateSpatialL2 d u)) a
  rw [h₁,h₂,h₃,h₄]

end ChaplyginBlowup.Acoustic
