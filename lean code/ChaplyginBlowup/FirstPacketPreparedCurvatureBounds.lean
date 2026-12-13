import ChaplyginBlowup.OuterUniformTailBudget
import ChaplyginBlowup.SoundProfileHessian
import ChaplyginBlowup.SoundProfileJet

noncomputable section

open Set InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

/-- Physical first-packet curvature, with the parent, leading wave and
finite tail kept separate for the signed Newton estimate. -/
def FirstPacketPreparedCurvature
    (T μ X z C η : ℝ) (U : SpaceTime → SoundState) : Prop :=
  let freq := outerLayerFrequency z 0
  let Y := Real.exp (z^(3/2:ℝ)/4)
  2 ≤ Y ∧ Y^4 = freq ∧ μ⁻¹ ≤ Y ∧ T ≤ Y ∧ 12/freq ≤ η ∧ 8/Y ≤ η ∧
    (C*μ^2)*T^2/Real.pi^2 ≤ 1/16 ∧
    ∃ lead tail soundCap : ℝ,
      0 ≤ lead ∧ lead*T^2/Real.pi^2 ≤ η/2 ∧ 0 ≤ tail ∧ tail ≤ Y ∧
      0 ≤ soundCap ∧ soundCap ≤ Y ∧
      ∀ (t : Icc (0:ℝ) T) x,
        let c (y : Space) := (U (t,y)).snd
        let H := fderiv ℝ (gradient (fun y : Space => (1-(c y)^2)/2)) x
        |c x| ≤ soundCap ∧ ‖gradient c x‖ ≤ soundCap ∧ ‖fderiv ℝ (gradient c) x‖ ≤ soundCap ∧
        ‖H‖ ≤ (C+2*C*(64*Real.exp 6+1)+2)*(μ^2*X^1000*Real.exp z) ∧
        ∀ e : Space, ⟪H e,e⟫_ℝ ≤ (C*μ^2+lead+tail*(freq⁻¹+(freq^2)⁻¹))*‖e‖^2

end ChaplyginBlowup.Seed
