import ChaplyginBlowup.FiniteL2FrozenTraceForcing
import ChaplyginBlowup.FrozenCoefficientJetEquation

/-! Continuity of the actual differentiated force with the freezing point
varying. It follows from the two terms in the differentiated rate equation. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 4200000 in
omit [Fintype ι] in
theorem continuousOn_finiteL2Trace_frozen_forcing {T : ℝ} {O : Set D} (hO : IsOpen O)
    (d : ι → D) (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O)
    (m : ℕ) :
    let R (x y : D) := traceClmApply T (A y-A x) (W y)+g y
    let jet (x : D) (w : Fin m → ι) := iteratedFDerivWithin ℝ m (R x) O x (d ∘ w)
    ContinuousOn (fun x => finiteL2Trace (jet x)) O := by
  intro R jet
  let B := traceClmApply (E := E) (F := E) T
  let P (x : D) := B (A x) (W x)+g x
  have hP : ContDiffOn ℝ ∞ P O := (contDiffOn_traceClmApply hA hW).add hg
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hEval (u : D → Trace T E) (hu : ContDiffOn ℝ ∞ u O) (w : Fin m → ι) :
      ContinuousOn (fun x => iteratedFDerivWithin ℝ m u O x (d ∘ w)) O :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => D) (Trace T E) (d ∘ w)).continuous.comp_continuousOn
      (hu.continuousOn_iteratedFDerivWithin hm hO.uniqueDiffOn)
  have hWord (w : Fin m → ι) : ContinuousOn (fun x => jet x w) O := by
    let V (x : D) := iteratedFDerivWithin ℝ m W O x (d ∘ w)
    have hOrder : EqOn (fun x => jet x w)
        (fun x => iteratedFDerivWithin ℝ m P O x (d ∘ w) - B (A x) (V x)) O := by
      intro x hx
      have hFreeze := iteratedFDerivWithin_bilinear_eq_frozen_add
        (D := D) (V := Trace T (E →L[ℝ] E)) (W := Trace T E) (X := Trace T E)
        B hO.uniqueDiffOn hx hA hW hg m (d ∘ w)
      change iteratedFDerivWithin ℝ m P O x (d ∘ w) = B (A x) (V x)+jet x w at hFreeze
      change jet x w = iteratedFDerivWithin ℝ m P O x (d ∘ w) - B (A x) (V x)
      rw [hFreeze,add_sub_cancel_left]
    have hB : ContinuousOn (fun x => B (A x) (V x)) O := by
      have hB' := contDiffOn_traceClmApply (hA.of_le (show (0:ℕ∞ω) ≤ ∞ from zero_le))
        (contDiffOn_zero.mpr (hEval W hW w))
      exact hB'.continuousOn
    exact ((hEval P hP w).sub hB).congr hOrder
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → ι => E)).symm
  have hJoint (w : Fin m → ι) : Continuous (fun z : O × Icc (0:ℝ) T => jet z.1 w z.2) := by
    have hComp : Continuous (fun z : O => jet z w) := continuousOn_iff_continuous_domRestrict.mp (hWord w)
    exact continuous_eval.comp (hComp.prodMap continuous_id)
  exact L.continuous.comp (continuous_pi hJoint)

end ChaplyginBlowup.TimeSobolev
