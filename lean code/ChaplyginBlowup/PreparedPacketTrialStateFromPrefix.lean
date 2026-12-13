import ChaplyginBlowup.SoundProfileClosedStateDistances

/-! Apply the strict state margins to the finite field on the correction slab. -/

noncomputable section
open Set Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 5000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_trialState_from_parentMargins
    {T a R Peak freq d D ν e P₀ : ℝ} {N : ℕ}
    {X normal amplitude v₀ : SpaceTime → Space} {c₀ φ : SpaceTime → ℝ}
    {K : Set Space} {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T a R N N X normal K (fun z => (v₀ z,c₀ z)) φ amp
      (fun z => (f z.2 • amplitude z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hN : 2 ≤ N) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (hd : 0 < d) (hν : 0 ≤ ν) (he : 0 ≤ e) (hdcap : d⁻¹ ≤ P₀) (hDcap : D ≤ P₀)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let Z (z : SpaceTime) : SoundState := (v₀ z,c₀ z)+∑ i ∈ Finset.Icc 1 N,
      (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    EqOn (fun z => (v z,c z)) Z S →
    (∀ z ∈ S, d+2*e ≤ c₀ z ∧ c₀ z ≤ D-2*e ∧ ‖v₀ z‖+2*(1+ν)*e ≤ ν*c₀ z) →
    (N:ℝ)*Bflow*freq⁻¹ ≤ e →
    (∀ z ∈ S, d+e ≤ c z ∧ c z ≤ D-e ∧ ‖v z‖+(1+ν)*e ≤ ν*c z) ∧
    (∀ z ∈ S, d ≤ c z ∧ c z ∈ Icc P₀⁻¹ P₀) := by
  intro I S Bword Bflow Z hAgree hOld hClose
  have hState (z : SpaceTime) (hz : z ∈ S) :
      d+e ≤ c z ∧ c z ≤ D-e ∧ ‖v z‖+(1+ν)*e ≤ ν*c z := by
    obtain ⟨lo,hi,hSub⟩ := hOld z hz
    have hDist : ‖(v z,c z)-(v₀ z,c₀ z)‖ ≤ e := by
      have hs : (v z,c z) = Z z := hAgree hz
      rw [hs]
      exact (P.closedPhaseGraph_stateDistances hN hT hf hPeak hAmp z hz).1.trans hClose
    exact preparedPacket_stateMargins_of_stateDistance hν hDist lo hi hSub
  have hFloor : P₀⁻¹ ≤ d := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hd) hdcap
  refine ⟨hState, ?_⟩
  intro z hz
  obtain ⟨lo,hi,_⟩ := hState z hz
  have hLow := (le_add_of_nonneg_right he).trans lo
  exact ⟨hLow,hFloor.trans hLow,hi.trans ((sub_le_self _ he).trans hDcap)⟩

end ChaplyginBlowup.Acoustic
