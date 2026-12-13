import ChaplyginBlowup.PiolaSobolevOrderCost

/-! Count the constants in the fixed mass projection estimate.
    The higher density norm is used once, against the lower raw source. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9500000 in
theorem acousticPressure_Sobolev_coefficientGrowth
    {κ D K P B₀ B₁ Bsup F₀ F H : ℝ} (hκ : 0 < κ) (hD : 0 ≤ D) (hP : 2 ≤ P)
    (hK : 0 ≤ K) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBsup : 0 ≤ Bsup)
    (hF₀ : 0 ≤ F₀) (hF : F₀ ≤ F) (hH : 0 ≤ H)
    {a b m : ℕ} (ha : 1 ≤ a)
    (hκP : κ⁻¹ ≤ P^a) (hDP : κ+D ≤ P^a) (hKP : K ≤ P^a)
    (hB₀P : B₀ ≤ P^a) (hBsupP : Bsup ≤ P^a)
    (hB₁P : B₁ ≤ P^(a*(m+1))*Real.exp ((a:ℝ)*((m:ℝ)+1)^4)*H) :
    let R₀ := max 2 ((2:ℝ)^b*Bsup/κ)
    let L := R₀^(1+2*b)*((κ+D)*F₀/κ)
    let R := max 2 (K*(6:ℝ)^m*B₀/κ)
    let E := (κ+D)*F+K*(2:ℝ)^m*B₁*((3:ℝ)^(b+1)*L)
    let d := (3*a+b)*(1+2*b)+a
    let C := 12*a+d+2*(b+1)+13+a+1
    (2:ℝ)^m*(F+R^(1+2*(m-b))*(L+E/κ)) ≤
      P^(C*(m+1))*Real.exp ((C:ℝ)*((m:ℝ)+1)^4)*(F+H*F₀) := by
  intro R₀ L R E d C
  let C₀ := 12*a+d+2*(b+1)+13
  let δ := F+H*F₀
  let x := (m:ℝ)+1
  let A := P^(C₀*(m+1))*Real.exp ((C₀:ℝ)*x^4)
  have hP₁ : 1 ≤ P := one_le_two.trans hP
  have hδ : 0 ≤ δ := add_nonneg (hF₀.trans hF) (mul_nonneg hH hF₀)
  have hκD : 0 ≤ κ+D := add_nonneg hκ.le hD
  have hBound := piolaFixedOrder_Sobolev_coefficientGrowth (T := 0) (b := b) (m := m)
    (F₀ := (κ+D)*F₀) (F := (κ+D)*F) le_rfl hκ hP hK hB₀ hB₁ hBsup
    (mul_nonneg hκD hF₀) (mul_le_mul_of_nonneg_left hF hκD) hH ha
    (by simpa only [zero_div,add_zero] using one_le_pow₀ (n := a) hP₁)
    hκP hKP hB₀P hBsupP hB₁P
  have hEst : (2:ℝ)^m*(R^(1+2*(m-b))*(L+E/κ)) ≤ A*((κ+D)*δ) := by
    have hR : K*B₀*(6:ℝ)^m = K*(6:ℝ)^m*B₀ := by ring
    have hE : (κ+D)*F+K*B₁*(2:ℝ)^m*(3:ℝ)^(b+1)*L = E := by dsimp only [E]; ring
    have hδ' : (κ+D)*F+H*((κ+D)*F₀) = (κ+D)*δ := by dsimp only [δ]; ring
    simp only [zero_div,add_zero,one_mul,hR] at hBound
    change (2:ℝ)^m*(R^(1+2*(m-b))*(L+((κ+D)*F+K*B₁*(2:ℝ)^m*(3:ℝ)^(b+1)*L)/κ)) ≤
      A*((κ+D)*F+H*((κ+D)*F₀)) at hBound
    rwa [hE,hδ'] at hBound
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀]; omega
  have hTwo : (2:ℝ)^m ≤ A := calc
    _ ≤ P^m := pow_le_pow_left₀ zero_le_two hP _
    _ ≤ P^(C₀*(m+1)) := pow_le_pow_right₀ hP₁ (by
      rw [Nat.mul_comm]
      exact (Nat.le_succ m).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (m+1) hC₀))
    _ ≤ A := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  have hPpower : 1+P^a ≤ P^(a+1) := calc
    _ ≤ P^a+P^a := add_le_add (one_le_pow₀ hP₁) le_rfl
    _ = P^a*2 := by ring
    _ ≤ P^a*P := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = _ := (pow_succ P a).symm
  have hOne : a+1 ≤ (a+1)*(m+1) := calc
    a+1 = (a+1)*1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le m))
  have hExponent : C₀*(m+1)+(a+1) ≤ C*(m+1) := calc
    _ ≤ C₀*(m+1)+(a+1)*(m+1) := Nat.add_le_add_left hOne _
    _ = (C₀+(a+1))*(m+1) := (Nat.add_mul _ _ _).symm
    _ = C*(m+1) := congrArg (fun k : ℕ => k*(m+1)) (by dsimp only [C₀,C]; omega)
  have hLoss : A*P^(a+1) ≤ P^(C*(m+1))*Real.exp ((C:ℝ)*x^4) := calc
    _ = P^(C₀*(m+1)+(a+1))*Real.exp ((C₀:ℝ)*x^4) := by
      dsimp only [A]
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hP₁ hExponent)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show C₀ ≤ C by dsimp only [C₀,C]; omega)) (by positivity)))
      (Real.exp_pos _).le (by positivity)
  calc
    _ = (2:ℝ)^m*F+(2:ℝ)^m*(R^(1+2*(m-b))*(L+E/κ)) := by ring
    _ ≤ A*δ+A*((κ+D)*δ) :=
      add_le_add (mul_le_mul hTwo (le_add_of_nonneg_right (mul_nonneg hH hF₀))
        (hF₀.trans hF) hA₀) hEst
    _ ≤ A*δ+A*(P^a*δ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDP hδ) hA₀)
    _ = (A*(1+P^a))*δ := by ring
    _ ≤ (A*P^(a+1))*δ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPpower hA₀) hδ
    _ ≤ _ := mul_le_mul_of_nonneg_right hLoss hδ

end ChaplyginBlowup.Acoustic
