import ChaplyginBlowup.JacobiMaterialCoefficientBounds

/-! Order dependence of the physical coefficient and product bounds in Dz. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

def correctedMatrixOrder (j : ℕ) : ℝ := ((j:ℝ)+2)^((j+1)^3)

theorem correctedMatrixOrder_one_le (j : ℕ) : 1 ≤ correctedMatrixOrder j :=
  one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) j] : (1:ℝ) ≤ (j:ℝ)+2)

theorem correctedMatrixOrder_mono : Monotone correctedMatrixOrder := by
  intro b m hb
  exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.add_le_add_right hb 2) : (b:ℝ)+2 ≤ (m:ℝ)+2) _).trans
    (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α := ℝ) m]) (Nat.pow_le_pow_left (Nat.succ_le_succ hb) _))

theorem correctedMatrixOrder_eq_exp (j : ℕ) :
    correctedMatrixOrder j = Real.exp (((j:ℝ)+1)^3*Real.log ((j:ℝ)+2)) := by
  have h := Real.exp_nat_mul (Real.log ((j:ℝ)+2)) ((j+1)^3)
  rw [Real.exp_log (by positivity)] at h
  push_cast at h
  exact h.symm

/-- The bounds are separate so the largest background Sobolev norm multiplies
only the fixed-order norm in the two-endpoint product inequality. -/
theorem correctedMatrix_prefactors {a R : ℝ} (ha : |a| ≤ 2) (hR : 1 ≤ R)
    (j : ℕ) (hj : 5 ≤ j) :
    let w := |a| *(max 1 (R⁻¹))^(j+1)*(2:ℝ)^((j+1)^2)
    (1+(2:ℝ)^j*w)*(3:ℝ)^(j+1) ≤ correctedMatrixOrder j ∧
    (2:ℝ)^j*2^j*3^(j+1) ≤ correctedMatrixOrder j := by
  intro w
  let x := (j:ℝ)+2
  have h₂ : 2 ≤ x := by dsimp only [x]; linarith only [Nat.cast_nonneg (α := ℝ) j]
  have h₃ : 3 ≤ x := by dsimp only [x]; exact_mod_cast (by omega : 3 ≤ j+2)
  have hx := zero_le_two.trans h₂
  have hx₁ := one_le_two.trans h₂
  have hInv : max 1 R⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hR)
  have hw : w ≤ x^(1+(j+1)^2) := by
    dsimp only [w]
    rw [hInv,one_pow,mul_one,pow_add,pow_one]
    exact mul_le_mul (ha.trans h₂) (pow_le_pow_left₀ zero_le_two h₂ _) (by positivity) hx
  have hsum : 1+(2:ℝ)^j*w ≤ x^(j+(1+(j+1)^2)+1) := by
    have hh : (2:ℝ)^j*w ≤ x^(j+(1+(j+1)^2)) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ zero_le_two h₂ _) hw (by dsimp only [w]; positivity) (by positivity)
    have hp : 1 ≤ x^(j+(1+(j+1)^2)) := one_le_pow₀ hx₁
    calc
      _ ≤ x^(j+(1+(j+1)^2))+x^(j+(1+(j+1)^2)) := add_le_add hp hh
      _ = x^(j+(1+(j+1)^2))*2 := by ring
      _ ≤ _ := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hIndex : j+(1+(j+1)^2)+1+(j+1) ≤ (j+1)^3 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    ring_nf
    omega
  have hIndex' : j+j+(j+1) ≤ (j+1)^3 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    ring_nf
    omega
  constructor
  · calc
      _ ≤ x^(j+(1+(j+1)^2)+1)*x^(j+1) := mul_le_mul hsum (pow_le_pow_left₀ (by norm_num) h₃ _) (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hx₁ hIndex
  · calc
      _ ≤ x^j*x^j*x^(j+1) := mul_le_mul (mul_le_mul (pow_le_pow_left₀ zero_le_two h₂ _)
        (pow_le_pow_left₀ zero_le_two h₂ _) (by positivity) (by positivity)) (pow_le_pow_left₀ (by norm_num) h₃ _)
        (by positivity) (by positivity)
      _ ≤ _ := by rw [← pow_add,← pow_add]; exact pow_le_pow_right₀ hx₁ hIndex'

end ChaplyginBlowup.Acoustic
