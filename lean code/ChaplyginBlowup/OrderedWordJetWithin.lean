import ChaplyginBlowup.OrderedDerivatives
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The ordered derivatives on the open label set can also be read from the
within derivatives there. Smoothness is required only on that set. -/

noncomputable section

open Filter Set
open scoped ContDiff
namespace ChaplyginBlowup

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem iteratedFDerivWithin_apply_orderedWord {O : Set D} (hO : IsOpen O)
    {f : D → E} (hf : ContDiffOn ℝ ∞ f O) (m : ℕ) (w : Fin m → D)
    {x : D} (hx : x ∈ O) :
    iteratedFDerivWithin ℝ m f O x w = orderedDerivative (List.ofFn w) f x := by
  have hAt := hf.contDiffAt (hO.mem_nhds hx)
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn (hAt.of_le hm) hx]
  clear hAt hm
  induction m generalizing x with
  | zero => simp [orderedDerivative]
  | succ m ih =>
    have hAt := hf.contDiffAt (hO.mem_nhds hx)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
      hAt.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    rw [hd.iteratedFDeriv_succ_apply_left', List.ofFn_succ]
    have hEq : EqOn (fun y => iteratedFDeriv ℝ m f y (Fin.tail w))
        (orderedDerivative (List.ofFn (Fin.tail w)) f) O :=
      fun y hy => ih (Fin.tail w) hy
    exact directional_congr hO (w 0) hEq hx

end ChaplyginBlowup
