import ChaplyginBlowup.RayAmplitudeJointCoefficient
import ChaplyginBlowup.LinearPathUniqueness
import ChaplyginBlowup.LinearPathJointSmooth

/-! The amplitude from the physical normal and velocity Jacobian is
jointly smooth before and after the particle readout. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev

set_option maxHeartbeats 9400000 in
theorem amplitudePath_smoothOn {T : ℝ} (hT : 0 < T)
    {M : Space → Trace T (Space →L[ℝ] Space)} {m : Space → Trace T Space}
    (hM : ContDiff ℝ ∞ M) (hm : ContDiff ℝ ∞ m)
    (hn : ∀ a t, m a t ≠ 0) {x : Space → Space} (hx : ContDiff ℝ ∞ x)
    {F U : Space → Trace T Space} (hF : ContDiff ℝ ∞ F)
    (h₀ : ∀ a, U a (leftEndpoint hT.le) = x a)
    (hU : ∀ a (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (U a))
      (amplitudeRhs (M a t) (m a t) (U a t)+F a t) (Icc 0 T) t) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (M z.2) z.1) S →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (m z.2) z.1) S →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (F z.2) z.1) S →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (U z.2) z.1) S := by
  intro I S hM' hm' hF'
  obtain ⟨B,hB,hRep⟩ := exists_amplitudeCoefficient_paths hM hm hn
  let L (z : SpaceTime) := traceExtension hT.le (B z.2) z.1
  have hL : ContDiffOn ℝ ∞ L S :=
    contDiffOn_of_amplitudeRhs hM' hm'
      (fun z _ => hn z.2 (projIcc 0 T hT.le z.1))
      (fun z _ u => hRep z.2 (projIcc 0 T hT.le z.1) u)
  have hEq (a : Space) : U a = linearPathSolution hT.le (B a) (F a) (x a) := by
    refine eq_linearPathSolution_of_hasDerivWithinAt hT.le (B a) (F a) (x a) (U a) (h₀ a) ?_
    intro t
    rw [hRep]
    exact hU a t
  have h := linearPathSolution_eval_smoothOn hT hx hB hF hL hF' []
  refine h.congr ?_
  intro z _
  change traceExtension hT.le (U z.2) z.1 =
    traceExtension hT.le (linearPathSolution hT.le (B z.2) (F z.2) (x z.2)) z.1
  rw [hEq]

end ChaplyginBlowup.Ray
