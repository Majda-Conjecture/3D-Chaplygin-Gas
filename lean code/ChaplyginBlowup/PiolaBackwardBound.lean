import ChaplyginBlowup.TimeConstrainedPrimitive

/-! The original T/pi bound on the projected backward primitive. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

theorem meanZeroTimeSubspace_backwardIntegral_norm_le (hT : 0 < T)
    (V : Submodule ℝ E) [CompleteSpace V] :
    ‖(meanZeroTimeSubspace hT.le V).starProjection.comp (timeBackwardIntegral hT.le)‖ ≤ T / Real.pi := by
  let W := meanZeroTimeSubspace hT.le V
  change ‖W.starProjection.comp (timeBackwardIntegral hT.le)‖ ≤ _
  have hP : W.starProjection.adjoint = W.starProjection := (isSelfAdjoint_starProjection _).star_eq
  rw [← timeForwardIntegral_adjoint hT,← hP,← adjoint_comp,LinearIsometryEquiv.norm_map]
  exact timeForwardIntegral_meanZeroSubspace_norm_le hT V

end ChaplyginBlowup.TimeSobolev
