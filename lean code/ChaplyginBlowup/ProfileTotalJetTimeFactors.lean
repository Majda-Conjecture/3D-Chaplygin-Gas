import ChaplyginBlowup.DerivativeWeight
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The remaining time-order factors from a Leibniz sum are absorbed
by one factorial increment and one fixed growth factor per time derivative. -/

noncomputable section

open Finset
namespace ChaplyginBlowup.Ray

def profileTimeFactor (L : ℝ) (k : ℕ) : ℝ := L^k*(k.factorial:ℝ)^2

theorem profileTimeFactor_nonneg {L : ℝ} (hL : 0 ≤ L) (k : ℕ) : 0 ≤ profileTimeFactor L k := by
  unfold profileTimeFactor
  positivity

theorem profileTimeFactor_succ (L : ℝ) (k : ℕ) :
    profileTimeFactor L (k+1) = (L*((k:ℝ)+1)^2)*profileTimeFactor L k := by
  simp only [profileTimeFactor,pow_succ L,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

private theorem profileTimeFactor_mul_le {L : ℝ} (hL : 0 ≤ L) {k j : ℕ} (hj : j ≤ k) :
    profileTimeFactor L j * profileTimeFactor L (k-j) ≤ profileTimeFactor L k := by
  have h₁ := Nat.le_of_dvd (Nat.factorial_pos (j+(k-j))) (Nat.factorial_mul_factorial_dvd_factorial_add j (k-j))
  rw [Nat.add_sub_of_le hj] at h₁
  have h₂ : (j.factorial:ℝ)*((k-j).factorial:ℝ) ≤ (k.factorial:ℝ) := by exact_mod_cast h₁
  have h₃ : L^j*L^(k-j) = L^k := by rw [← pow_add,Nat.add_sub_of_le hj]
  calc
    _ = (L^j*L^(k-j))*((j.factorial:ℝ)*((k-j).factorial:ℝ))^2 := by unfold profileTimeFactor; ring
    _ ≤ _ := by
      rw [h₃,profileTimeFactor]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _) (pow_nonneg hL _)

theorem sum_profileTimeFactors_mul_le {L C D : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (k s : ℕ) :
    (∑ j ∈ range (k+1), 3*((C*profileTimeFactor L j)*
      (D*((↑(k-j):ℝ)+1)^s*profileTimeFactor L (k-j)))) ≤
      3*C*D*((k:ℝ)+1)^(s+1)*profileTimeFactor L k := by
  have hK := profileTimeFactor_nonneg hL k
  calc
    _ ≤ ∑ _j ∈ range (k+1), (3*C*D)*(((k:ℝ)+1)^s*profileTimeFactor L k) := by
      apply sum_le_sum
      intro j hj
      have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hkj : (↑(k-j):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.sub_le k j
      have hPow := pow_le_pow_left₀ (show 0 ≤ (↑(k-j):ℝ)+1 by positivity) (add_le_add hkj (le_refl (1:ℝ))) s
      calc
        _ = (3*C*D)*(((↑(k-j):ℝ)+1)^s*(profileTimeFactor L j * profileTimeFactor L (k-j))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hPow (profileTimeFactor_mul_le hL hjk)
          (mul_nonneg (profileTimeFactor_nonneg hL _) (profileTimeFactor_nonneg hL _)) (by positivity)) (by positivity)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ]; ring

end ChaplyginBlowup.Ray
