import ChaplyginBlowup.SoundEulerRepresentation
import ChaplyginBlowup.WeightedAdjacentNorms
import ChaplyginBlowup.ConjugatingWeight

/-! The weighted spatial and closed-slab time jets of the physical seed. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

def WeightedSeedStateClass (flow : Flow) (T aw R logBudget : ℝ) : Prop :=
  ∃ (ζ : Fin 3 → ℝ → Space → AcousticFibre) (H K A : ℝ),
    ContDiff ℝ 2 (fun y : SpaceTime => ζ 0 y.1 y.2) ∧
    (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = flowSoundField flow (t,x)) ∧
    (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
    1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ logBudget ∧
    ∀ i m (t : Icc (0:ℝ) T),
      let ν := densityMeasure fun x => conjugatingWeight aw R x ^ 2
      let F := iteratedFDeriv ℝ m (ζ i t)
      let L := H*K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16)
      MemLp F 2 ν ∧ lpNorm F 2 ν ≤ L ∧ ∀ x, conjugatingWeight aw R x*‖F x‖ ≤ L

theorem WeightedSeedStateClass.mono {flow : Flow} {T aw R B B' : ℝ}
    (h : WeightedSeedStateClass flow T aw R B) (big : B ≤ B') : WeightedSeedStateClass flow T aw R B' := by
  obtain ⟨ζ,H,K,A,hz,id,ds,ha,hk,hj,price,jets⟩ := h
  exact ⟨ζ,H,K,A,hz,id,ds,ha,hk,hj,price.trans big,jets⟩

end ChaplyginBlowup.Seed
