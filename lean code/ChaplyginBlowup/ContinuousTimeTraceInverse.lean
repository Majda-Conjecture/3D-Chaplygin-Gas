import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Pointwise invertibility on the closed time interval gives inversion
in the Banach algebra of continuous operator traces. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {R D : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

set_option maxHeartbeats 7800000 in
theorem timeTrace_isUnit_and_inverse_apply {T : ℝ} (A : Trace T R)
    (hA : ∀ t, IsUnit (A t)) :
    IsUnit A ∧ ∀ t, (Ring.inverse A) t = Ring.inverse (A t) := by
  let B : Trace T R :=
    ⟨fun t => Ring.inverse (A t),by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hi := differentiableAt_inverse (𝕜 := ℝ) (R := R) (hA t)
      exact hi.continuousAt.comp A.continuous.continuousAt⟩
  let u : (Trace T R)ˣ :=
    ⟨A,B,ContinuousMap.ext (fun t => Ring.mul_inverse_cancel (A t) (hA t)),
      ContinuousMap.ext (fun t => Ring.inverse_mul_cancel (A t) (hA t))⟩
  refine ⟨u.isUnit,fun t => ?_⟩
  change (Ring.inverse (u : Trace T R)) t = _
  rw [Ring.inverse_unit]
  rfl

set_option maxHeartbeats 7500000 in
theorem timeTrace_ringInverse_contDiffOn {T : ℝ} {O : Set D} {n : ℕ∞ω}
    (A : D → Trace T R) (hA : ContDiffOn ℝ n A O)
    (hUnit : ∀ x ∈ O, ∀ t, IsUnit (A x t)) :
    ContDiffOn ℝ n (fun x => Ring.inverse (A x)) O := by
  intro x hx
  obtain ⟨u,hu⟩ := (timeTrace_isUnit_and_inverse_apply (A x) (hUnit x hx)).1
  have h := contDiffAt_ringInverse (𝕜 := ℝ) (R := Trace T R) (n := n) u
  have h' : ContDiffAt ℝ n (Ring.inverse : Trace T R → Trace T R) (A x) := hu ▸ h
  exact h'.comp_contDiffWithinAt x (hA x hx)

end ChaplyginBlowup.TimeSobolev
