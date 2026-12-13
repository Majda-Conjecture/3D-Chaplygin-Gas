import ChaplyginBlowup.SeedFiniteHistoryStep
import ChaplyginBlowup.SeedProjectedMeanCancellation
import ChaplyginBlowup.SeedProjectedLongitudinalSource

/-! Identify at any completed index the actual transverse profile and
the projected source in its equation, keeping the mean, the incoming
longitudinal term and the final coefficient on the same recursion history. -/
noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Angle

variable {T p : ℝ} {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {initial V : ℕ → SoundProfile} {N : ℕ}

theorem FiniteProfileConstruction.incoming_longitudinal
    (h : FiniteProfileConstruction T p Z m initial N V) (hT : 0 < T) (hp : 0 < p) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ (fun z => (Z z).snd) S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0) → (∀ z ∈ S, m z ≠ 0) →
    ContDiffOn ℝ ∞ (initial 2) Ω →
    (∀ e ∈ Ω, ∃ a : ℝ, (initial 2 e).fst = a • m e.1) →
    ContDiffOn ℝ ∞ (V N) Ω ∧ ∀ e ∈ Ω, ∃ a : ℝ, (V N e).fst = a • m e.1 := by
  intro S Ω hc hm hc₀ hm₀ hi hiPar
  cases h with
  | initialPair => exact ⟨hi,hiPar⟩
  | @next n W prev F L κ P K K' hK hK' hF hL hData hSource hMean hOff hZero hEq =>
    simp only [Function.update_self]
    obtain ⟨_,_,Rt,Rl,_,hRl,_,_,_,_,_,_,_,hP⟩ := hEq
    have hSmooth := longitudinalPrimitive_contDiffOn hT hp.le hc hm hc₀ hm₀ hRl
    refine ⟨hSmooth.congr (fun e he => hP e he),?_⟩
    intro e he
    let r := normalizedPrimitive p (fun θ => Rl (e.1,θ)) e.2
    refine ⟨-(-r.snd/((Z e.1).snd*‖m e.1‖^2)),?_⟩
    rw [hP e he]
    exact (neg_smul _ _).symm

end ChaplyginBlowup.Seed
