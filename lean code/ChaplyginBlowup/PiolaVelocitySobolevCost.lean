import ChaplyginBlowup.PiolaFixedOrderBudget

/-! Order dependence of the time-continuous part of the fixed
projected velocity estimate. The high coefficient is charged once,
against the velocity bound at the fixed base order. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 14000000 in
theorem piolaVelocity_SobolevTrace_coefficientGrowth
    {P κ C B A₀ A₁ E₀ E₁ F₀ F H : ℝ} (hP : 2 ≤ P) (hκ : 0 < κ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hF₀ : 0 ≤ F₀) (hF : F₀ ≤ F) (hH : 0 ≤ H)
    (a b m : ℕ)
    (hκP : κ⁻¹ ≤ P^a) (hCP : C ≤ P^a) (hBP : B ≤ P^a) (hA₀P : A₀ ≤ P^a) :
    let x := (m:ℝ)+1
    let X := P^(a*(m+1))*Real.exp ((a:ℝ)*x^4)
    E₀ ≤ P^a*F₀ → E₁ ≤ X*F → A₁ ≤ X*H →
    let R₀ := max 2 (1+2*(6:ℝ)^b*B/κ)
    let L := R₀^(1+2*b)*((3:ℝ)^b*E₀/κ)
    let D := C*(6:ℝ)^m
    let R := max 2 (1+D*A₀/κ)
    let d₀ := (2+3*b+2*a)*(1+2*b)+2*b+2*a
    let d := 10*a+d₀+19
    L ≤ P^d₀*F₀ ∧
    (2:ℝ)^m*(R^(1+2*(m-b))*(L+((3:ℝ)^m*E₁+D*A₁*L)/κ)) ≤
      P^(d*(m+1))*Real.exp ((d:ℝ)*x^4)*(F+H*F₀) := by
  intro x X hE₀P hE₁P hA₁P R₀ L D R d₀ d
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hFpos := hF₀.trans hF
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁) (Real.one_le_exp (by positivity))
  have h₂ : ∀ j : ℕ, (2:ℝ)^j ≤ P^j := pow_le_pow_left₀ zero_le_two hP
  have h₃ (j : ℕ) : (3:ℝ)^j ≤ P^(2*j) := by
    rw [pow_mul P 2 j]
    exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (3:ℝ) ≤ (2:ℝ)^2).trans (h₂ 2)) _
  have h₆ (j : ℕ) : (6:ℝ)^j ≤ P^(3*j) := by
    rw [pow_mul P 3 j]
    exact pow_le_pow_left₀ (by norm_num) ((by norm_num : (6:ℝ) ≤ (2:ℝ)^3).trans (h₂ 3)) _
  have hOnePlus {z : ℝ} {k : ℕ} (hz : z ≤ P^k) : 1+z ≤ P^(k+1) := calc
    _ ≤ P^k+P^k := add_le_add (one_le_pow₀ hP₁) hz
    _ = 2*P^k := (two_mul _).symm
    _ ≤ P*P^k := mul_le_mul_of_nonneg_right hP (pow_nonneg hP₀ _)
    _ = _ := (pow_succ' P k).symm
  have hRbase : R₀ ≤ P^(2+3*b+2*a) := by
    apply max_le
    · exact hP.trans (by simpa only [pow_one] using
        pow_le_pow_right₀ hP₁ (show 1 ≤ 2+3*b+2*a by omega))
    · refine (hOnePlus (k := 1+3*b+2*a) ?_).trans (pow_le_pow_right₀ hP₁ (by omega))
      rw [div_eq_mul_inv]
      calc
        _ ≤ P*P^(3*b)*P^a*P^a := mul_le_mul
          (mul_le_mul (mul_le_mul hP (h₆ b) (by positivity) hP₀) hBP hB (by positivity))
          hκP (inv_nonneg.mpr hκ.le) (by positivity)
        _ = _ := by simp only [pow_add,pow_one,two_mul]; ring
  have hBase : L ≤ P^d₀*F₀ := by
    have hTerm : (3:ℝ)^b*E₀/κ ≤ P^(2*b+2*a)*F₀ := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ P^(2*b)*(P^a*F₀)*P^a :=
          mul_le_mul (mul_le_mul (h₃ b) hE₀P hE₀ (by positivity)) hκP (by positivity) (by positivity)
        _ = _ := by simp only [pow_add,two_mul]; ring
    calc
      _ ≤ (P^(2+3*b+2*a))^(1+2*b)*(P^(2*b+2*a)*F₀) :=
        mul_le_mul (pow_le_pow_left₀ ((by norm_num : 0 ≤ (2:ℝ)).trans (le_max_left _ _)) hRbase _)
          hTerm (by positivity) (by positivity)
      _ = _ := by
        rw [show d₀ = (2+3*b+2*a)*(1+2*b)+(2*b+2*a) by dsimp only [d₀]; omega,
          pow_add P ((2+3*b+2*a)*(1+2*b)) (2*b+2*a),pow_mul P (2+3*b+2*a) (1+2*b)]
        ring
  have hA : 1+C*A₀/κ ≤ P^(3*a+1) := by
    apply hOnePlus
    calc
      C*A₀/κ = C*A₀*κ⁻¹ := div_eq_mul_inv _ _
      _ ≤ P^a*P^a*P^a := mul_le_mul (mul_le_mul hCP hA₀P hA₀ (by positivity))
        hκP (by positivity) (by positivity)
      _ = _ := by rw [show 3*a = a+a+a by omega,pow_add,pow_add]
  have hRbound : R^(1+2*(m-b)) ≤ P^(2*(3*a+1)*(m+1))*Real.exp (12*x^2) := by
    have hRle : R ≤ max 2 ((1+C*A₀/κ)*(6:ℝ)^m) := by
      apply max_le_max le_rfl
      have hSix : 1 ≤ (6:ℝ)^m := one_le_pow₀ (by norm_num)
      calc
        1+D*A₀/κ ≤ (6:ℝ)^m+D*A₀/κ := add_le_add hSix le_rfl
        _ = _ := by dsimp only [D]; ring
    exact (pow_le_pow_left₀ ((by norm_num : 0 ≤ (2:ℝ)).trans (le_max_left _ _)) hRle _).trans
      (piolaFixedOrder_coefficient_growth (m := m) (b := b) hP (by omega) hA)
  let e := 2*a+3*m+d₀
  let W := P^e*X
  have hW (k : ℕ) (hk : k ≤ e) : P^k*X ≤ W :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ hk) (zero_le_one.trans hX)
  have hL : 0 ≤ L := by dsimp only [L,R₀]; positivity
  have hLF : L ≤ W*F := hBase.trans (mul_le_mul
    ((le_mul_of_one_le_right (by positivity) hX).trans (hW d₀ (by dsimp only [e]; omega)))
    hF hF₀ (by dsimp only [W]; positivity))
  have hForcing : (3:ℝ)^m*E₁/κ ≤ W*F := calc
    _ = (3:ℝ)^m*E₁*κ⁻¹ := div_eq_mul_inv _ _
    _ ≤ P^(2*m)*(X*F)*P^a := mul_le_mul (mul_le_mul (h₃ m) hE₁P hE₁ (by positivity))
      hκP (by positivity) (by positivity)
    _ = (P^(2*m+a)*X)*F := by rw [pow_add P (2*m) a]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hW _ (by dsimp only [e]; omega)) hFpos
  have hMixed : D*A₁*L/κ ≤ W*(H*F₀) := calc
    _ = ((C*(6:ℝ)^m)*A₁)*L*κ⁻¹ := div_eq_mul_inv _ _
    _ ≤ ((P^a*P^(3*m))*(X*H))*(P^d₀*F₀)*P^a := mul_le_mul
      (mul_le_mul (mul_le_mul (mul_le_mul hCP (h₆ m) (by positivity) (by positivity)) hA₁P hA₁
        (by positivity)) hBase hL (by positivity)) hκP (by positivity) (by positivity)
    _ = _ := by dsimp only [W,e]; simp only [pow_add]; ring
  have hSplit : L+((3:ℝ)^m*E₁+D*A₁*L)/κ ≤ P*W*(F+H*F₀) := calc
    _ ≤ W*F+W*F+W*(H*F₀) := by rw [add_div,← add_assoc]; exact add_le_add (add_le_add hLF hForcing) hMixed
    _ ≤ 2*W*(F+H*F₀) := by
      have hmixed : 0 ≤ W*(H*F₀) := by dsimp only [W]; positivity
      nlinarith only [hmixed]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (by dsimp only [W]; positivity))
      (add_nonneg hFpos (mul_nonneg hH hF₀))
  refine ⟨hBase,?_⟩
  let M := F+H*F₀
  have hM : 0 ≤ M := add_nonneg hFpos (mul_nonneg hH hF₀)
  have hPow : m+2*(3*a+1)*(m+1)+1+e+a*(m+1) ≤ d*(m+1) := by
    have he : d*(m+1) =
        (m+2*(3*a+1)*(m+1)+1+e+a*(m+1))+(3*a*m+d₀*m+13*m+a+16) := by
      dsimp only [d,e]
      ring
    rw [he]
    exact Nat.le_add_right _ _
  have hExp : 12*x^2+(a:ℝ)*x^4 ≤ (d:ℝ)*x^4 := by
    have hx' := pow_le_pow_right₀ hx (show (2:ℕ) ≤ 4 by decide)
    have hd : (a:ℝ)+12 ≤ (d:ℝ) := by exact_mod_cast (show a+12 ≤ d by dsimp only [d]; omega)
    calc
      _ ≤ 12*x^4+(a:ℝ)*x^4 := add_le_add (mul_le_mul_of_nonneg_left hx' (by norm_num)) le_rfl
      _ = ((a:ℝ)+12)*x^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
  calc
    _ ≤ P^m*((P^(2*(3*a+1)*(m+1))*Real.exp (12*x^2))*(P*W*M)) :=
      mul_le_mul (h₂ m) (mul_le_mul hRbound hSplit (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = P^(m+2*(3*a+1)*(m+1)+1+e+a*(m+1))*Real.exp (12*x^2+(a:ℝ)*x^4)*M := by
      dsimp only [W,X]
      simp only [pow_add,pow_one,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hP₁ hPow)
      (Real.exp_le_exp.mpr hExp) (Real.exp_pos _).le (by positivity)) hM

end ChaplyginBlowup.Acoustic
