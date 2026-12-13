import ChaplyginBlowup.SoundProfileCompletedNewtonReadouts

/-! Compare the actual finite phase graph to its own exact parent in
the pointwise state bounds needed by the Newton trial. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_phaseGraph_stateDistance {T freq C : ℝ} {N : ℕ}
    (hf : 1 ≤ freq) (old : SpaceTime → SoundState) (φ : SpaceTime → ℝ)
    (V : ℕ → SoundProfile) :
    let I := Icc (0:ℝ) T
    let levels := Finset.Icc 1 N
    let U (z : SpaceTime) := old z+∑ i ∈ levels, (freq⁻¹)^i • V i (phaseGraph freq φ z)
    (∀ i ∈ levels, ∀ (t : I) (y : Space × ℝ), ‖V i ((t,y.1),y.2)‖ ≤ C) →
    ∀ (t : I) x, ‖U (t,x)-old (t,x)‖ ≤ (N:ℝ)*C*freq⁻¹ := by
  intro I levels U hV t x
  let z : SpaceTime := (t,x)
  let β := freq*φ z
  have hInv : 0 ≤ freq⁻¹ := inv_nonneg.mpr (zero_le_one.trans hf)
  have hInv₁ : freq⁻¹ ≤ 1 := (inv_le_one₀ (zero_lt_one.trans_le hf)).mpr hf
  have hTerm (i : ℕ) (hi : i ∈ levels) : ‖(freq⁻¹)^i • V i (phaseGraph freq φ z)‖ ≤ C*freq⁻¹ := by
    have hPow : (freq⁻¹)^i ≤ freq⁻¹ := by
      simpa only [pow_one] using pow_le_pow_of_le_one hInv hInv₁ (mem_Icc.mp hi).1
    have hRead : ‖V i (phaseGraph freq φ z)‖ ≤ C := hV i hi t (x,β)
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hInv _)]
    exact (mul_le_mul hPow hRead (norm_nonneg _) hInv).trans_eq (mul_comm _ _)
  have hDiff : U z-old z = ∑ i ∈ levels, (freq⁻¹)^i • V i (phaseGraph freq φ z) := by dsimp only [U]; abel
  change ‖U z-old z‖ ≤ _
  rw [hDiff]
  calc
    _ ≤ ∑ i ∈ levels, ‖(freq⁻¹)^i • V i (phaseGraph freq φ z)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ levels, C*freq⁻¹ := sum_le_sum hTerm
    _ = _ := by simp only [sum_const,nsmul_eq_mul,levels,Nat.card_Icc,Nat.add_sub_cancel]; ring

/-- The same finite state retains the smaller sound and Mach margins
once the state perturbation fits the prescribed uniform tolerance. -/
theorem preparedPacket_stateMargins_of_stateDistance {d D ν e : ℝ} {u v : SoundState}
    (hν : 0 ≤ ν) (hDist : ‖u-v‖ ≤ e)
    (hcLo : d+2*e ≤ v.snd) (hcHi : v.snd ≤ D-2*e)
    (hMach : ‖v.fst‖+2*(1+ν)*e ≤ ν*v.snd) :
    d+e ≤ u.snd ∧ u.snd ≤ D-e ∧ ‖u.fst‖+(1+ν)*e ≤ ν*u.snd := by
  have hSound : |u.snd-v.snd| ≤ e :=
    (by simpa only [Prod.snd_sub,Real.norm_eq_abs] using (norm_snd_le (u-v)) : |u.snd-v.snd| ≤ ‖u-v‖).trans hDist
  have hV : ‖u.fst-v.fst‖ ≤ e := (by simpa only [Prod.fst_sub] using (norm_fst_le (u-v)) :
    ‖u.fst-v.fst‖ ≤ ‖u-v‖).trans hDist
  have hVel : ‖u.fst‖ ≤ ‖v.fst‖+e := by
    calc
      _ = ‖(u.fst-v.fst)+v.fst‖ := by rw [sub_add_cancel]
      _ ≤ ‖u.fst-v.fst‖+‖v.fst‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hV]
  have hSound' := abs_le.mp hSound
  have hSoundWeight := mul_le_mul_of_nonneg_left hSound'.1 hν
  refine ⟨by linarith only [hcLo,hSound'.1],by linarith only [hcHi,hSound'.2],?_⟩
  nlinarith only [hVel,hSoundWeight,hMach]

end ChaplyginBlowup.Acoustic
