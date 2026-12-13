import ChaplyginBlowup.RayParticleActivatedTimeComparison

/-! Absorb the explicit old-time comparison factors into one fixed
power. The inverse-time factor is controlled by the original history
budget, without an exponential-in-time comparison. -/

noncomputable section
namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 5000000 in
theorem history_time_factors_le {T B : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hB₁ : 1 ≤ B) (hTime : T⁻¹ ≤ B) :
    let K := 2*(1+T^2)*(B*(1+B*T))^2
    let P := 2*B*(1+T)^2+3*B^2*T^2
    let L₂ := B*K*P+1
    let L₁ := B*L₂+(B+9*B^2)*B
    L₂ ≤ 177*B^7 ∧ L₁ ≤ 187*B^8 ∧
      L₂/Real.sqrt T+Real.sqrt T*L₁ ≤ 364*B^8 := by
  intro K P L₂ L₁
  have hB : 0 ≤ B := zero_le_one.trans hB₁
  have hT₂ : T^2 ≤ 1 := pow_le_one₀ hT.le hT₁
  have hB₂ : B ≤ B^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ hB₁ (show 1 ≤ 2 by decide)
  have hBT : B*T ≤ B := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hT₁ hB
  have hX : B*(1+B*T) ≤ 2*B^2 := by
    calc
      _ ≤ B*(B+B) := mul_le_mul_of_nonneg_left (add_le_add hB₁ hBT) hB
      _ = _ := by ring
  have hK : K ≤ 16*B^4 := by
    calc
      _ ≤ (2*(1+1))*((2*B^2)^2) := mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hT₂) (by norm_num))
        (pow_le_pow_left₀ (by positivity) hX 2) (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  have hP : P ≤ 11*B^2 := by
    have hs : (1+T)^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hT₁]) 2
    calc
      _ ≤ 2*B*4+3*B^2 := add_le_add
        (mul_le_mul_of_nonneg_left (by simpa only [show (2:ℝ)^2 = 4 by norm_num] using hs) (by positivity))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hT₂ (by positivity : 0 ≤ 3*B^2))
      _ ≤ 11*B^2 := by nlinarith only [hB₂]
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hP₀ : 0 ≤ P := by dsimp only [P]; positivity
  have hL₂ : L₂ ≤ 177*B^7 := by
    calc
      _ ≤ B*(16*B^4)*(11*B^2)+1 := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hK hB) hP hP₀ (by positivity)) le_rfl
      _ = 176*B^7+1 := by ring
      _ ≤ 177*B^7 := by linarith only [one_le_pow₀ hB₁ (n := 7)]
  have hL₁ : L₁ ≤ 187*B^8 := by
    have hB₃ : B^3 ≤ B^8 := pow_le_pow_right₀ hB₁ (by decide)
    calc
      _ ≤ B*(177*B^7)+(B^2+9*B^2)*B := add_le_add
        (mul_le_mul_of_nonneg_left hL₂ hB)
        (mul_le_mul_of_nonneg_right (add_le_add hB₂ le_rfl) hB)
      _ = 177*B^8+10*B^3 := by ring
      _ ≤ 187*B^8 := by linarith only [hB₃]
  have hS : Real.sqrt T ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by simpa using hT₁)
  have hInvS : 1/Real.sqrt T ≤ B := by
    rw [one_div,← Real.sqrt_inv]
    exact (Real.sqrt_le_left hB).mpr (hTime.trans hB₂)
  have hL₂₀ : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  have hL₁₀ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  refine ⟨hL₂,hL₁,?_⟩
  calc
    _ = L₂*(1/Real.sqrt T)+Real.sqrt T*L₁ := by ring
    _ ≤ (177*B^7)*B+1*(187*B^8) :=
      add_le_add (mul_le_mul hL₂ hInvS (by positivity) (by positivity))
        (mul_le_mul hS hL₁ hL₁₀ zero_le_one)
    _ = _ := by ring

/-- All displayed comparison factors fit one power chosen from the
fixed coefficient exponent k, before the current time and flow. -/
theorem history_time_factors_le_power (k : ℕ) {T Kh : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hKh : 2 ≤ Kh) (hTime : T⁻¹ ≤ Kh^k) :
    let B := Kh^k
    let K := 2*(1+T^2)*(B*(1+B*T))^2
    let P := 2*B*(1+T)^2+3*B^2*T^2
    let L₂ := B*K*P+1
    let L₁ := B*L₂+(B+9*B^2)*B
    L₂ ≤ Kh^(8*k+9) ∧ L₁ ≤ Kh^(8*k+9) ∧
      L₂/Real.sqrt T+Real.sqrt T*L₁ ≤ Kh^(8*k+9) := by
  intro B K P L₂ L₁
  have hKh₁ : 1 ≤ Kh := one_le_two.trans hKh
  have hB₁ : 1 ≤ B := one_le_pow₀ hKh₁
  obtain ⟨h₂,h₁,hTrace⟩ := history_time_factors_le hT hT₁ hB₁ hTime
  have hScale {c : ℝ} (hc : c ≤ 512) : c*B^8 ≤ Kh^(8*k+9) := by
    have hC : c ≤ Kh^9 := hc.trans ((by norm_num : (512:ℝ) ≤ 2^9).trans
      (pow_le_pow_left₀ zero_le_two hKh 9))
    calc
      _ ≤ Kh^9*B^8 := mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans hB₁) _)
      _ = _ := by dsimp only [B]; rw [← pow_mul,← pow_add]; congr 1; omega
  refine ⟨?_,h₁.trans (hScale (by norm_num)),hTrace.trans (hScale (by norm_num))⟩
  exact h₂.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB₁ (by decide : 7 ≤ 8))
    (by norm_num : (0:ℝ) ≤ 177)).trans (hScale (by norm_num)))

end ChaplyginBlowup.Ray
