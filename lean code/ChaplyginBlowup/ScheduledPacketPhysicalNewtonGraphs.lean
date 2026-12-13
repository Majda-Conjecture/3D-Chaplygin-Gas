import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphData
import ChaplyginBlowup.SoundProfileClosedResidual

/-! The actual weighted state and nonlinear source of one prescribed
finite phase sum, together with the quarter-frequency residual bounds.
The frequency, all modes and the physical weight radius are inputs. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

/-- Replacing the parent by its closed-cylinder representative preserves every
value of the normalized residual, including at the two time endpoints. -/
theorem normalizedProfileRemainderWithin_congr_parent {S : Set SpaceTime}
    {old measured : SpaceTime → SoundState} (same : EqOn old measured S)
    (N : ℕ) (r : ℝ) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) :
    EqOn (normalizedProfileRemainderWithin S N r old φ V)
      (normalizedProfileRemainderWithin S N r measured φ V) (S ×ˢ (univ : Set ℝ)) := by
  intro w hw
  simp only [normalizedProfileRemainderWithin,soundProfileCoefficientWithin,
    fderivWithin_congr' same hw.1,same hw.1]

end ChaplyginBlowup.Acoustic

namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Newton state and source graphs of the given finite sum, measured at
a common radius. The residual and its phase-space derivative use the
same modes, frequency and parent as the sum. -/
def ScheduledPacketPhysicalNewtonGraphs {T : ℝ} (hT : 0 < T) (freq Rcorr : ℝ)
    (b : ℕ) (hb : 6 ≤ b) (N : ℕ) (old : SpaceTime → SoundState)
    (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) : Prop :=
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let G := 1+Real.log freq
  let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
  let residual := normalizedProfileRemainderWithin S N freq⁻¹ old φ V
  ∃ (hf : 1 ≤ freq) (hRcorr : 1 ≤ Rcorr),
    PreparedPacketPhysicalNewtonGraphData (G := G) hT hf (by norm_num : 0 ≤ (5:ℝ)/4)
      hRcorr b hb N φ Z residual ∧
    ∃ Bφ Cmass Cmom : ℝ,
      let Yq := Real.exp (Real.log freq/4)
      1 ≤ Yq ∧ Yq^4 = freq ∧ 0 ≤ Bφ ∧ Bφ ≤ Yq ∧
        0 ≤ Cmass ∧ Cmass ≤ Yq ∧ 0 ≤ Cmom ∧ Cmom ≤ Yq ∧
        (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ Bφ) ∧
        (∀ (t : I) (y : Space × ℝ), |(residual ((t,y.1),y.2)).snd| ≤ Cmass) ∧
        ∀ (t : I) (y : Space × ℝ),
          ‖fderiv ℝ (fun w : Space × ℝ => (residual ((t,w.1),w.2)).fst) y‖ ≤ Cmom

/-- Smooth representatives of this very trial, with the strict state margin
on both faces and the actual residual at the finite truncation order. -/
theorem ScheduledPacketPhysicalNewtonGraphs.closed_representatives
    {T freq R : ℝ} {hT : 0 < T} {b N : ℕ} {hb : 6 ≤ b}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (graph : ScheduledPacketPhysicalNewtonGraphs hT freq R b hb N old φ V) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let trial (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
    ∀ measured : SpaceTime → SoundState, EqOn old measured S →
    let physical (w : SpaceTime) := measured w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
    let residual := normalizedProfileRemainderWithin S N freq⁻¹ measured φ V
    (∀ w ∈ S, (1/2:ℝ)+1/64 ≤ (trial w).snd ∧ (trial w).snd ≤ 2-1/64 ∧
      ‖(trial w).fst‖+(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*(trial w).snd) →
    ∃ (v : SpaceTime → Space) (c : SpaceTime → ℝ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 c ∧ EqOn (fun w => (v w,c w)) physical S ∧
      Nonempty (ClosedBackgroundSobolevPath hT c 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT v 0) ∧
      EqOn (soundResidual v c) (fun w => (freq⁻¹)^N • residual (phaseGraph freq φ w)) S ∧
      ∀ w ∈ S, (1/2:ℝ)+1/64 ≤ c w ∧ c w ≤ 2-1/64 ∧
        ‖v w‖+(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c w := by
  intro I S trial measured same physical residual margins
  obtain ⟨_,_,raw,_⟩ := graph
  obtain ⟨_,_,_,_,_,_,_,v,c,_,_,_,_,_,_,_,hv,hc,agree,_,cs,vs,_,_,equation,_⟩ := raw
  have onTrial : EqOn (fun w => (v w,c w)) trial S := agree
  have onPhysical : EqOn trial physical S := fun w hw => by simp only [trial,physical,same hw]
  have source := normalizedProfileRemainderWithin_congr_parent same N freq⁻¹ φ V
  refine ⟨v,c,hv,hc,onTrial.trans onPhysical,cs,vs,?_,?_⟩
  · intro w hw
    exact (equation hw).trans (congrArg ((freq⁻¹)^N • ·) (source (show phaseGraph freq φ w ∈ S ×ˢ univ from ⟨hw,Set.mem_univ _⟩)))
  intro w hw
  have point := margins w hw
  have atTrial : (v w,c w) = trial w := agree hw
  rw [← atTrial] at point
  exact point

end ChaplyginBlowup.Seed
