import ChaplyginBlowup.RayHistoryFixedCarrierReference

/-! The affine reference cost is polynomial in the same finite history
budget. The exponent is independent of the time interval and background. -/

noncomputable section
namespace ChaplyginBlowup.Ray

theorem history_reference_coefficient_le {T C D B N P : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hP : 1 ≤ P)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hCP : C ≤ P) (hDP : D ≤ P) (hBP : B ≤ P) (hNP : N ≤ P)
    (hTime : T⁻¹ ≤ P) :
    (2*(1+T^2)*(C*(1+D*T))^2)*(B^2*(1+T)^2+B^3*T^2)*(N/Real.sqrt T) ≤
      80*P^9 := by
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hInv : (Real.sqrt T)⁻¹ ≤ P :=
    ((inv_le_inv₀ (Real.sqrt_pos.mpr hT) hT).mpr
      (Real.le_sqrt_self_iff.mpr hT₁)).trans hTime
  have hDT : D*T ≤ P := (mul_le_mul_of_nonneg_left hT₁ hD).trans ((mul_one D).le.trans hDP)
  have hCD : C*(1+D*T) ≤ 2*P^2 := by
    nlinarith only [mul_le_mul hCP (add_le_add hP hDT) (by positivity : 0 ≤ 1+D*T) hP₀]
  have hK : 2*(1+T^2)*(C*(1+D*T))^2 ≤ 2*(1+1^2)*(2*P^2)^2 := by
    gcongr
  have hA₀ : B^2*(1+T)^2+B^3*T^2 ≤ P^2*(1+1)^2+P^3*1^2 := by
    gcongr
  have hA : B^2*(1+T)^2+B^3*T^2 ≤ 5*P^3 := by
    nlinarith only [hA₀,mul_le_mul_of_nonneg_left hP (sq_nonneg P)]
  have hN' : N/Real.sqrt T ≤ P^2 := by
    simpa only [div_eq_mul_inv,pow_two] using
      mul_le_mul hNP hInv (inv_nonneg.mpr (Real.sqrt_nonneg T)) hP₀
  calc
    _ ≤ (2*(1+1^2)*(2*P^2)^2)*(5*P^3)*P^2 := by gcongr
    _ = _ := by ring

theorem history_reference_coefficient_le_power (k : ℕ) {K T C D B N : ℝ}
    (hK : 2 ≤ K) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hCP : C ≤ K^k) (hDP : D ≤ K^k) (hBP : B ≤ K^k) (hNP : N ≤ K^k)
    (hTime : T⁻¹ ≤ K^k) :
    (2*(1+T^2)*(C*(1+D*T))^2)*(B^2*(1+T)^2+B^3*T^2)*(N/Real.sqrt T) ≤
      K^(9*k+7) := by
  have hConst : (80:ℝ) ≤ K^7 :=
    (by norm_num : (80:ℝ) ≤ 2^7).trans (pow_le_pow_left₀ zero_le_two hK 7)
  calc
    _ ≤ 80*(K^k)^9 := history_reference_coefficient_le hT hT₁
      (one_le_pow₀ (one_le_two.trans hK)) hC hD hB hN hCP hDP hBP hNP hTime
    _ ≤ K^7*(K^k)^9 := mul_le_mul_of_nonneg_right hConst
      (pow_nonneg (pow_nonneg (zero_le_two.trans hK) k) 9)
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mul_comm k 9,Nat.add_comm]

end ChaplyginBlowup.Ray
