import ChaplyginBlowup.MomentumTime

/-! The initialized particle map, its right inverse on the closed interval,
and the logarithmic bound for their actual spatial derivatives. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

def HasSeedFlowDistortion (flow : Flow) (T logBound : ℝ) : Prop :=
  ∃ (K : ℝ) (X Y : SpaceTime → Space), 1 ≤ K ∧ Real.log K ≤ logBound ∧
    (∀ x, X (0,x) = x) ∧
    (∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (flow.v t (X (t,x)))
      (Icc 0 T) (t:ℝ)) ∧ (∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x) ∧
    ∀ t : Icc (0:ℝ) T,
      eLpNorm (fderiv ℝ (fun x : Space => X (t,x))) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K ∧
      eLpNorm (fderiv ℝ (fun x : Space => Y (t,x))) ⊤ (volume : Measure Space) ≤ ENNReal.ofReal K

end ChaplyginBlowup.Seed
