import ChaplyginBlowup.SoundProfileClosedCostInduction

/-! Put the checked leading wave and its actual P₂ into the base of the
same polynomial majorant used by the subsequent finite steps. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

def firstSoundProfileLogCostConstant (C₀ Cg Ct Cs : ℝ) : ℝ :=
  (C₀+14+Cs*(2:ℝ)^32)*58*(272+10*Ct*(2:ℝ)^31)*(171+15*Cg*(2:ℝ)^32+2*Real.exp 1)

set_option maxHeartbeats 650000 in
theorem firstSoundProfileLogCosts_le_majorant {C₀ Cg Ct Cs Cmajor U Ξ ΞA : ℝ}
    (hC₀ : 1 ≤ C₀) (hCg : 0 ≤ Cg) (hCt : 0 ≤ Ct) (hCs : 0 ≤ Cs)
    (hC : 2*firstSoundProfileLogCostConstant C₀ Cg Ct Cs ≤ Cmajor) (hCa : 2*Real.exp 1 ≤ Cmajor)
    (N degree : ℕ) (hd : 66 ≤ degree) (hU : 0 ≤ U) (hΞ : 0 ≤ Ξ) (hΞA : 0 ≤ ΞA) :
    let Q := ((N+1:ℕ):ℝ)+1
    let V := (171+15*Cg*(2:ℝ)^32+2*Real.exp 1)*Q^31*U
    let U₁ := (272+10*Ct*(2:ℝ)^31)*Q^18*V
    let U₂ := (C₀+14+Cs*(2:ℝ)^32*Q^15)*((56+2*Q)*U₁)
    let M := finiteSoundProfileLevelMajorant Cmajor N degree 0
    U ≤ 2*Q*Ξ → U₂ ≤ M*Ξ ∧ 2*Q*(ΞA*Real.exp 1) ≤ M*ΞA := by
  intro Q V U₁ U₂ M hScale
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg (N+1))
  have hQ₀ := zero_le_one.trans hQ
  have hQe : Q = (N:ℝ)+2 := by simp only [Q,Nat.cast_add,Nat.cast_one]; ring
  have hMq : M = Cmajor*Q^degree := by change Cmajor*((N:ℝ)+2)^degree = _; rw [hQe]
  clear_value Q
  have hA : C₀+14+Cs*(2:ℝ)^32*Q^15 ≤ (C₀+14+Cs*(2:ℝ)^32)*Q^15 := by
    have h := le_mul_of_one_le_right (show 0 ≤ C₀+14 by positivity [zero_le_one.trans hC₀])
      (one_le_pow₀ hQ : 1 ≤ Q^15)
    calc
      _ ≤ (C₀+14)*Q^15+Cs*(2:ℝ)^32*Q^15 := add_le_add h le_rfl
      _ = _ := by ring
  have hB : 56+2*Q ≤ 58*Q := by linarith only [hQ]
  have hU₁ : 0 ≤ U₁ := by dsimp only [U₁,V]; positivity
  have hU₂ : U₂ ≤ firstSoundProfileLogCostConstant C₀ Cg Ct Cs*Q^65*U := by
    calc
      U₂ ≤ ((C₀+14+Cs*(2:ℝ)^32)*Q^15)*(58*Q*U₁) := mul_le_mul hA
        (mul_le_mul_of_nonneg_right hB hU₁) (by positivity) (by positivity [zero_le_one.trans hC₀])
      _ = _ := by dsimp only [U₁,V,firstSoundProfileLogCostConstant]; ring
  have hCmajor : 0 ≤ Cmajor := (mul_nonneg zero_le_two (Real.exp_nonneg _)).trans hCa
  have hConst : 0 ≤ firstSoundProfileLogCostConstant C₀ Cg Ct Cs := by
    unfold firstSoundProfileLogCostConstant
    positivity [zero_le_one.trans hC₀]
  constructor
  · rw [hMq]
    calc
      U₂ ≤ firstSoundProfileLogCostConstant C₀ Cg Ct Cs*Q^65*(2*Q*Ξ) := hU₂.trans
        (mul_le_mul_of_nonneg_left hScale (mul_nonneg hConst (pow_nonneg hQ₀ _)))
      _ = (2*firstSoundProfileLogCostConstant C₀ Cg Ct Cs)*Q^66*Ξ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hC (pow_le_pow_right₀ hQ hd)
        (pow_nonneg hQ₀ _) hCmajor) hΞ
  · rw [hMq]
    calc
      _ = (2*Real.exp 1)*Q*ΞA := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hCa
        (by simpa only [pow_one] using pow_le_pow_right₀ hQ (show 1 ≤ degree by omega)) hQ₀ hCmajor) hΞA

end ChaplyginBlowup.Acoustic
