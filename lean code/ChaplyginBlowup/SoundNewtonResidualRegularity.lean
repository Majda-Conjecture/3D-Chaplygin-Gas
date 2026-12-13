import ChaplyginBlowup.SoundNewtonRemainder
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! The physical Newton residual costs one joint derivative of the
current background. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

theorem soundResidual_contDiffOn_one_of_two {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v O) (hc : ContDiffOn ℝ 2 c O) :
    ContDiffOn ℝ 1 (soundResidual v c) O := by
  have hv₁ : ContDiffOn ℝ 1 v O := hv.of_le (by norm_num)
  have hc₁ : ContDiffOn ℝ 1 c O := hc.of_le (by norm_num)
  exact ((materialDerivative_contDiffOn_one_of_two hO hv₁ hv).sub
    (hc₁.smul (spatialGradient_contDiffOn_one_of_two hO hc))).prodMk
    ((materialDerivative_contDiffOn_one_of_two hO hv₁ hc).sub
      (hc₁.mul (spatialDivergence_contDiffOn_one_of_two hO hv)))

end ChaplyginBlowup.Acoustic
