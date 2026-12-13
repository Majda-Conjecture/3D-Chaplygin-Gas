import ChaplyginBlowup.SoundProfilePhaseGraphOutsidePacket

/-! Exterior equality in the space-time filter. The same finite mean
state reads out the time derivatives on the closed window, including
its one-sided endpoint derivatives. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Acoustic

theorem ClosedSoundProfilePrefix.phaseGraph_eventuallyEq_mean_outside_packetWithin
    {T w R ℓ L freq : ℝ} {N : ℕ}
    {X normal : SpaceTime → Space} {K : Set Space} {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp leading)
    (Y : SpaceTime → Space) (hL : 0 ≤ L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
    (hXY : ∀ (t : Icc (0:ℝ) T) x, X (t,Y (t,x)) = x)
    (hX : ∀ (t : Icc (0:ℝ) T) y, ‖X (t,y)‖ ≤ L*‖y‖) (z : SpaceTime) (hz : (ℓ/2)*L < ‖z.2‖) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let U (q : SpaceTime) := old q+∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i q+P.oscillation i (phaseGraph freq φ q))
    let M (q : SpaceTime) := old q+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • P.mean i q
    U =ᶠ[𝓝[S] z] M := by
  intro S U M
  have hOpen : IsOpen {q : SpaceTime | (ℓ/2)*L < ‖q.2‖} :=
    isOpen_lt continuous_const continuous_snd.norm
  have hNear : ∀ᶠ q in 𝓝 z, (ℓ/2)*L < ‖q.2‖ := hOpen.mem_nhds hz
  have hExterior := hNear.filter_mono (nhdsWithin_le_nhds (s := S))
  filter_upwards [self_mem_nhdsWithin, hExterior] with q hq hqExterior
  let t : Icc (0:ℝ) T := ⟨q.1,hq.1⟩
  have h := P.phaseGraph_eventuallyEq_mean_outside_packet (freq := freq) Y hL hK t (hXY t) (hX t) hqExterior
  simpa only [U,M,t,Prod.eta] using h.eq_of_nhds

end ChaplyginBlowup.Acoustic
