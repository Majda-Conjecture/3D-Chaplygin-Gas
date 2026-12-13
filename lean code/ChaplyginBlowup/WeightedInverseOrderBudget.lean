import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Iterate the order-by-order inverse estimate with one copy of the
highest coefficient norm. The output has the powers required by the
weighted right inverse in Section 3. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem weightedInverse_loss_le_fourthPower {x A B : ℝ} (hx : 1 ≤ x)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.exp (A*x^3*Real.log (x+1)+B*x^(4/3:ℝ)) ≤ Real.exp ((A+B)*x^4) := by
  have hx₀ := zero_le_one.trans hx
  have hLog : Real.log (x+1) ≤ x := by
    have h := Real.log_le_sub_one_of_pos (show 0 < x+1 by linarith)
    linarith only [h]
  have hPower : x^(4/3:ℝ) ≤ x^4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ A*x^3*x+B*x^4 := add_le_add
      (mul_le_mul_of_nonneg_left hLog (mul_nonneg hA (pow_nonneg hx₀ _)))
      (mul_le_mul_of_nonneg_left hPower hB)
    _ = _ := by ring

set_option maxHeartbeats 6000000 in
theorem weightedInverse_orderBudget {b m a : ℕ} (hbm : b ≤ m)
    {P : ℝ} (hP : 2 ≤ P) (U F B : ℕ → ℝ)
    (hF : ∀ j, 0 ≤ F j) (hB : ∀ j, 0 ≤ B j)
    (hFm : Monotone F) (hBm : Monotone B)
    (hBase : U b ≤ P^a*F b)
    (hStep : ∀ j, b ≤ j → j < m →
      U (j+1) ≤ (P^(a*(j+2))*Real.exp ((a:ℝ)*((j:ℝ)+2)^4))*
        (U j+F (j+1)+B (j+1)*F b)) :
    U m ≤ P^((a+1)*(m+1)^2)*Real.exp ((a:ℝ)*((m:ℝ)+1)^5)*(F m+B m*F b) := by
  let K (j : ℕ) := P^((a+1)*(j+1)^2)*Real.exp ((a:ℝ)*((j:ℝ)+1)^5)
  let S := F m+B m*F b
  have hP₀ : 0 ≤ P := by linarith
  have hP₁ : 1 ≤ P := by linarith
  have hS : 0 ≤ S := add_nonneg (hF m) (mul_nonneg (hB m) (hF b))
  have hK (j : ℕ) : 1 ≤ K j := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP₁) (Real.one_le_exp (by positivity))
  suffices H : ∀ j, b ≤ j → j ≤ m → U j ≤ K j*S by exact H m hbm le_rfl
  intro j hbj
  induction j, hbj using Nat.le_induction with
  | base =>
      intro _
      have hPow : a ≤ (a+1)*(b+1)^2 := by
        calc
          a ≤ a+1 := Nat.le_succ a
          _ = (a+1)*1 := (Nat.mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (by
            have h : 1 ≤ b+1 := by omega
            simpa only [one_pow] using pow_le_pow_left' h 2)
      have hShift : P^a ≤ K b := by
        unfold K
        exact (pow_le_pow_right₀ hP₁ hPow).trans
          (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
      have hFb : F b ≤ S := (hFm hbm).trans (le_add_of_nonneg_right (mul_nonneg (hB m) (hF b)))
      exact hBase.trans (mul_le_mul hShift hFb (hF b) (zero_le_one.trans (hK b)))
  | succ j hbj ih =>
      intro hjm
      have hj : j < m := by omega
      have hCold : U j ≤ K j*S := ih hj.le
      have hIn : F (j+1)+B (j+1)*F b ≤ S :=
        add_le_add (hFm hjm) (mul_le_mul_of_nonneg_right (hBm hjm) (hF b))
      have hR : U j+F (j+1)+B (j+1)*F b ≤ 2*K j*S := by
        rw [add_assoc,two_mul,add_mul]
        exact add_le_add hCold (hIn.trans (le_mul_of_one_le_left hS (hK j)))
      have hA : (a+1)*(j+1)^2+a*(j+2)+1 ≤ (a+1)*(j+2)^2 := by
        have h₁ : a*(j+2)+1 ≤ (a+1)*(j+2) := by rw [Nat.add_mul,one_mul]; omega
        have h₂ : (j+2)^2 = (j+1)^2+(j+2)+(j+1) := by ring
        calc
          _ ≤ (a+1)*(j+1)^2+(a+1)*(j+2) := by omega
          _ ≤ (a+1)*(j+1)^2+(a+1)*(j+2)+(a+1)*(j+1) := Nat.le_add_right _ _
          _ = _ := by simp only [h₂,Nat.mul_add]
      let x := (j:ℝ)+1
      have hx : 0 ≤ x := by positivity
      have hGrow : x^5+(x+1)^4 ≤ (x+1)^5 := by
        calc
          _ = x*x^4+(x+1)^4 := by ring
          _ ≤ x*(x+1)^4+(x+1)^4 := add_le_add
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx
              (show x ≤ x+1 from le_add_of_nonneg_right zero_le_one) 4) hx) le_rfl
          _ = _ := by ring
      have ha : (a:ℝ)*((j:ℝ)+2)^4+(a:ℝ)*((j:ℝ)+1)^5 ≤ (a:ℝ)*((j:ℝ)+1+1)^5 := by
        have h := mul_le_mul_of_nonneg_left hGrow (by positivity : 0 ≤ (a:ℝ))
        rw [mul_add,add_comm] at h
        simpa only [x,show (j:ℝ)+1+1 = j+2 by ring] using h
      have hCoeff : 2*P^((a+1)*(j+1)^2+a*(j+2)) ≤ P^((a+1)*(j+1+1)^2) := by
        calc
          _ ≤ P*P^((a+1)*(j+1)^2+a*(j+2)) := mul_le_mul_of_nonneg_right hP (by positivity)
          _ = P^((a+1)*(j+1)^2+a*(j+2)+1) := by
            let k := (a+1)*(j+1)^2+a*(j+2)
            change P*P^k = P^(k+1)
            exact (mul_comm P (P^k)).trans (pow_succ P k).symm
          _ ≤ _ := pow_le_pow_right₀ hP₁ (by simpa only [Nat.add_assoc,one_add_one_eq_two] using hA)
      calc
        U (j+1) ≤ (P^(a*(j+2))*Real.exp ((a:ℝ)*((j:ℝ)+2)^4))*
          (2*K j*S) := (hStep j hbj hj).trans (mul_le_mul_of_nonneg_left hR (by positivity))
        _ = (2*P^((a+1)*(j+1)^2+a*(j+2)))*
          Real.exp ((a:ℝ)*((j:ℝ)+2)^4+(a:ℝ)*((j:ℝ)+1)^5)*S := by
          rw [pow_add,Real.exp_add]
          unfold K
          ring
        _ ≤ K (j+1)*S := by
          dsimp only [K]
          rw [Nat.cast_add,Nat.cast_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hCoeff (Real.exp_le_exp.mpr ha)
            (Real.exp_pos _).le (by positivity)) hS

end ChaplyginBlowup.Acoustic
