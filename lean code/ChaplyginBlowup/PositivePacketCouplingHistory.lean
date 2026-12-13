import ChaplyginBlowup.OuterExactLayerHistory
import Mathlib.Data.Fin.Tuple.Basic

/-! The measured center couplings along a single finite outer history. -/

noncomputable section
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Coupling ratios all the way from the original unit seed to this layer. -/
def OuterPacketCouplingHistory {μ z : ℝ} {n : ℕ} (layer : ExactOuterLayer μ z n) : Prop :=
  ∃ past : Fin (n+1) → ℝ, past 0 = 1 ∧ past (Fin.last n) = layer.coupling ∧
    ∀ i : Fin n, |past i.succ/past i.castSucc-1| ≤ 22*(outerFrameScale z i ^ 4)⁻¹

/-- Extend the same list of couplings by the ratio measured between the
physical parent and the new child. -/
theorem OuterPacketCouplingHistory.on_successor {μ z : ℝ} {n : ℕ}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
    (history : OuterPacketCouplingHistory parent)
    (step : |child.coupling/parent.coupling-1| ≤ 22*(outerFrameScale z n ^ 4)⁻¹) :
    OuterPacketCouplingHistory child := by
  obtain ⟨past,start,tip,ratios⟩ := history
  let extended : Fin (n+2) → ℝ := Fin.snoc (α := fun _ => ℝ) past child.coupling
  refine ⟨extended,?_,Fin.snoc_last _ _,?_⟩
  · simpa only [extended,Fin.snoc_apply_zero] using start
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change |Fin.snoc (α := fun _ => ℝ) past child.coupling (Fin.last (n+1)) /
        Fin.snoc (α := fun _ => ℝ) past child.coupling (Fin.last n).castSucc-1| ≤ 22*(outerFrameScale z n ^ 4)⁻¹
      simpa only [Fin.snoc_last,Fin.snoc_castSucc,tip] using step
    · change |Fin.snoc (α := fun _ => ℝ) past child.coupling k.succ.castSucc /
        Fin.snoc (α := fun _ => ℝ) past child.coupling k.castSucc.castSucc-1| ≤ 22*(outerFrameScale z k ^ 4)⁻¹
      simpa only [Fin.snoc_castSucc] using ratios k

end ChaplyginBlowup.Seed
