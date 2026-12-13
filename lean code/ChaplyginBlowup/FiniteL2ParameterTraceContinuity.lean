import ChaplyginBlowup.FiniteL2TimeTrace
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The actual ordered derivative arrays of smooth data and trajectories
are continuous in the label. Evaluation then gives measurable slices. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {D E ι : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 4200000 in
omit [Fintype ι] in
theorem continuousOn_finiteL2_parameterJets {O : Set D} (hO : UniqueDiffOn ℝ O)
    (d : ι → D) (a : D → E) (ha : ContDiffOn ℝ ∞ a O) (m : ℕ) :
    ContinuousOn (fun x => (WithLp.toLp 2 (fun w : Fin m → ι =>
      iteratedFDerivWithin ℝ m a O x (d ∘ w)) : FiniteL2Array (Fin m → ι) E)) O := by
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → ι => E)).symm
  refine L.continuous.comp_continuousOn (continuousOn_pi.mpr fun w => ?_)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => D) E (d ∘ w)).continuous.comp_continuousOn
    (ha.continuousOn_iteratedFDerivWithin hm hO)

set_option maxHeartbeats 4100000 in
omit [Fintype ι] in
theorem continuousOn_finiteL2Trace_parameterJets {T : ℝ} {O : Set D} (hO : UniqueDiffOn ℝ O)
    (d : ι → D) (W : D → Trace T E) (hW : ContDiffOn ℝ ∞ W O) (m : ℕ) :
    ContinuousOn (fun x => finiteL2Trace (fun w : Fin m → ι =>
      iteratedFDerivWithin ℝ m W O x (d ∘ w))) O := by
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  let jet (x : D) (w : Fin m → ι) := iteratedFDerivWithin ℝ m W O x (d ∘ w)
  have hWord (w : Fin m → ι) : ContinuousOn (fun x => jet x w) O :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => D) (Trace T E) (d ∘ w)).continuous.comp_continuousOn
      (hW.continuousOn_iteratedFDerivWithin hm hO)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → ι => E)).symm
  have hJoint (w : Fin m → ι) : Continuous (fun z : O × Icc (0:ℝ) T => jet z.1 w z.2) := by
    have hComp : Continuous (fun z : O => jet z w) := continuousOn_iff_continuous_domRestrict.mp (hWord w)
    exact continuous_eval.comp (hComp.prodMap continuous_id)
  exact L.continuous.comp (continuous_pi hJoint)

end ChaplyginBlowup.TimeSobolev
