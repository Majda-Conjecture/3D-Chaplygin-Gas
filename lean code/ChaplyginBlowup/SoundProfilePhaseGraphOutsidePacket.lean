import ChaplyginBlowup.SoundProfilePreparedSoundSplit

/-! Outside the actual transported support the finite state is the parent
plus the mean sum locally. Spatial derivatives there see no fast phase. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_eventuallyEq_mean_outside_packet
    {T w R freq ℓ L : ℝ} {N : ℕ} {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    {lead : SoundProfile} (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp lead)
    (Y : SpaceTime → Space) (hL : 0 ≤ L)
    (hK : K ⊆ Metric.closedBall 0 (ℓ/2)) (t : Icc (0:ℝ) T)
    (hXY : ∀ y : Space, X (t,Y (t,y)) = y)
    (hX : ∀ y : Space, ‖X (t,y)‖ ≤ L*‖y‖) {x : Space} (hx : (ℓ/2)*L < ‖x‖) :
    let U (y : Space) := old (t,y)+∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i (t,y)+P.oscillation i (phaseGraph freq φ (t,y)))
    let Z (y : Space) := old (t,y)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • P.mean i (t,y)
    U =ᶠ[𝓝 x] Z := by
  intro U Z
  have hSet : IsOpen {y : Space | (ℓ/2)*L < ‖y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hSet.mem_nhds hx] with y hy
  have hYK : Y (t,y) ∉ K := by
    intro hyK
    have hNorm := mem_closedBall_zero_iff.mp (hK hyK)
    have h := (hX (Y (t,y))).trans (mul_le_mul_of_nonneg_left hNorm hL)
    rw [hXY,mul_comm L] at h
    exact (not_le_of_gt hy) h
  have hZero (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : P.oscillation i (phaseGraph freq φ (t,y)) = 0 := by
    have hz := P.oscillation_support i hi t (Y (t,y)) hYK (freq*φ (t,y))
    rw [hXY] at hz
    exact hz
  change old (t,y)+(∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
    (P.mean i (t,y)+P.oscillation i (phaseGraph freq φ (t,y)))) = old (t,y)+_
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [hZero i hi,add_zero]

end ChaplyginBlowup.Acoustic
