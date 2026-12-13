import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Time derivatives are obtained by differentiating the same trace equation
on the whole closed slab. Their continuity includes the activation time. -/

noncomputable section

open Set
open scoped ContDiff
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 7800000 in
theorem forcedTrace_timeDerivatives {T : ℝ} (hT : 0 < T)
    (B : Trace T (E →L[ℝ] E)) (f W : Trace T E)
    (hB : ContDiffOn ℝ ∞ (traceExtension hT.le B) (Icc 0 T))
    (hf : ContDiffOn ℝ ∞ (traceExtension hT.le f) (Icc 0 T))
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le W)
      (B t (W t)+f t) (Icc 0 T) (t:ℝ)) :
    let w := traceExtension hT.le W
    let I := Icc (0:ℝ) T
    let F (t : ℝ) := traceExtension hT.le B t (w t)+traceExtension hT.le f t
    ContDiffOn ℝ ∞ w I ∧ ∀ m : ℕ,
      ContinuousOn (iteratedDerivWithin m w I) I ∧
      EqOn (iteratedDerivWithin (m+1) w I) (iteratedDerivWithin m F I) I := by
  intro w I F
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hR (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt w (F t) I t := by
    simpa only [w,F,I,traceExtension,projIcc_of_mem hT.le ht] using hRate ⟨t,ht⟩
  have hDeriv : EqOn (derivWithin w I) F I := fun t ht => (hR t ht).derivWithin (hI t ht)
  have hSmooth : ContDiffOn ℝ ∞ w I := by
    apply contDiffOn_infty.mpr
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr (fun t ht => (hR t ht).continuousWithinAt)
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_derivWithin hI]
      refine ⟨fun t ht => (hR t ht).differentiableWithinAt,by simp,?_⟩
      exact (((contDiffOn_infty.mp hB n).clm_apply ih).add (contDiffOn_infty.mp hf n)).congr hDeriv
  refine ⟨hSmooth,fun m => ⟨(contDiffOn_infty.mp hSmooth m).continuousOn_iteratedDerivWithin le_rfl hI,?_⟩⟩
  intro t ht
  rw [iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr hDeriv ht

end EulerLinearDuhamel.Evolution
