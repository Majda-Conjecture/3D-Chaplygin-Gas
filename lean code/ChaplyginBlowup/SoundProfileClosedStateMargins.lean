import ChaplyginBlowup.SoundProfileClosedStateDistances

/-! Pay the state distance of the same completed finite profile before
reading the strict sound and Mach margins on the closed slab. -/

noncomputable section
open Set Finset
namespace ChaplyginBlowup.Acoustic
open DerivativeWeight

theorem preparedPacket_stateDistance_le_of_quarter_frequency
    {freq Y e C : ℝ} (hY : 1 ≤ Y) (scale : Y^4 = freq) (he : 0 < e)
    (hC : C ≤ Y) (hePay : e⁻¹ ≤ Y) : C*freq⁻¹ ≤ e := by
  have hf : 0 < freq := scale ▸ pow_pos (zero_lt_one.trans_le hY) 4
  rw [mul_inv_le_iff₀ hf]
  have hPaid : 1 ≤ e*Y := (inv_le_iff_one_le_mul₀' he).mp hePay
  calc
    C ≤ Y := hC
    _ ≤ e*Y^2 := by
      simpa only [one_mul,pow_two,mul_assoc] using
        mul_le_mul_of_nonneg_right hPaid (zero_le_one.trans hY)
    _ ≤ e*freq := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ hY (by decide : (2:ℕ) ≤ 4)).trans_eq scale) he.le

/-- The finite coefficient is chosen from the completed prefix before
the new frequency. Both endpoints use the same actual phase graph. -/
theorem ClosedSoundProfilePrefix.closedPhaseGraph_stateMargins_of_quarter_frequency
    {T w R Peak freq Y d D ν e : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak)
    (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak) (hν : 0 ≤ ν) (he : 0 < e) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4,
      (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bstate := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
    let U (z : SpaceTime) := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    1 ≤ Y → Y^4 = freq → (N:ℝ)*Bstate ≤ Y → e⁻¹ ≤ Y →
    (∀ z ∈ S, d+2*e ≤ c z ∧ c z ≤ D-2*e ∧ ‖v z‖+2*(1+ν)*e ≤ ν*c z) →
    ∀ z ∈ S, d+e ≤ (U z).snd ∧ (U z).snd ≤ D-e ∧
      ‖(U z).fst‖+(1+ν)*e ≤ ν*(U z).snd ∧
      |(U z).snd-c z| ≤ (((Finset.Icc 2 N).card:ℝ)*Bstate)*(freq^2)⁻¹ := by
  intro I S Bword Bstate V U hY scale hCost hPay hParent z hz
  have hDistance : ‖U z-(v z,c z)‖ ≤ (N:ℝ)*Bstate*freq⁻¹ ∧
      |(U z).snd-c z| ≤ (((Finset.Icc 2 N).card:ℝ)*Bstate)*(freq^2)⁻¹ :=
    P.closedPhaseGraph_stateDistances hN hT hf hPeak hAmp z hz
  have hSmall := preparedPacket_stateDistance_le_of_quarter_frequency hY scale he hCost hPay
  have hState := preparedPacket_stateMargins_of_stateDistance hν (hDistance.1.trans hSmall)
    (hParent z hz).1 (hParent z hz).2.1 (hParent z hz).2.2
  exact ⟨hState.1,hState.2.1,hState.2.2,hDistance.2⟩

end ChaplyginBlowup.Acoustic
