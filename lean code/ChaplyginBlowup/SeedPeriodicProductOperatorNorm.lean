import ChaplyginBlowup.SeedPeriodicFastProductForm

/-! The two fixed operator norms in the unaveraged fast term. The
bilinear maps use the same normed spaces as the time and angle
product estimates. -/
noncomputable section
open ContinuousLinearMap
namespace ChaplyginBlowup.Seed
open Acoustic

private abbrev bilinearNorm {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) : ℝ := ‖B‖

private theorem bilinearNorm_nonneg {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) : 0 ≤ bilinearNorm B := norm_nonneg B

abbrev periodicFastProductNorm : ℝ :=
  bilinearNorm (E := SoundState) (F := SoundState) (G := Space →L[ℝ] SoundState)
    periodicFastProductForm

theorem periodicFastProductNorm_nonneg : 0 ≤ periodicFastProductNorm :=
  bilinearNorm_nonneg (E := SoundState) (F := SoundState) (G := Space →L[ℝ] SoundState)
    periodicFastProductForm

abbrev periodicEvaluationNorm : ℝ :=
  bilinearNorm (E := Space) (F := Space →L[ℝ] SoundState) (G := SoundState)
    (ContinuousLinearMap.apply ℝ SoundState)

theorem periodicEvaluationNorm_nonneg : 0 ≤ periodicEvaluationNorm :=
  bilinearNorm_nonneg (E := Space) (F := Space →L[ℝ] SoundState) (G := SoundState)
    (ContinuousLinearMap.apply ℝ SoundState)

end ChaplyginBlowup.Seed
