import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Combine the actual Chapter 3 growth and the two strong time rates
without changing the derivative order of the background factor. -/

noncomputable section

namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 7500000 in
theorem physicalTimeCoefficient_le_of_spatialBounds
    {P D A T α : ℝ} (hP : 1 ≤ P) (hA : 0 ≤ A) (hα : 0 ≤ α)
    (d a₀ b j : ℕ) (hj : b+2 ≤ j)
    (hAL : A ≤ P^a₀) (hT : Real.sqrt T ≤ P^a₀) :
    let growth (m : ℕ) := P^(d*(m+1)^2)*Real.exp ((d:ℝ)*((m:ℝ)+1)^5)
    let K := growth j*Real.sqrt T
    let Klo := growth (b+2)*Real.sqrt T*(2+α*P^a₀)
    let H := 6*(D*(2:ℝ)^(9*j^2))^2*(1+A)^2
    H*(2+K+Klo) ≤ 24*D^2*(5+α)*
      P^(d*(j+1)^2+4*a₀)*Real.exp ((d:ℝ)*((j:ℝ)+1)^5+18*((j:ℝ)+1)^2) := by
  intro growth K Klo H
  let p := P^a₀
  let q := (2:ℝ)^(18*j^2)
  have hp : 1 ≤ p := one_le_pow₀ hP
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hd : 0 ≤ (d:ℝ) := by positivity
  have hg₁ (m : ℕ) : 1 ≤ growth m := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (Real.one_le_exp (by positivity))
  have hg (m : ℕ) : 0 ≤ growth m := zero_le_one.trans (hg₁ m)
  have hgm : growth (b+2) ≤ growth j := by
    have hN : d*(b+2+1)^2 ≤ d*(j+1)^2 :=
      Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.succ_le_succ hj) 2)
    have hJ : ((b+2:ℕ):ℝ)+1 ≤ (j:ℝ)+1 := add_le_add (Nat.cast_le.mpr hj) le_rfl
    exact mul_le_mul (pow_le_pow_right₀ hP hN)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hJ 5) hd))
      (Real.exp_nonneg _) (pow_nonneg hP₀ _)
  have hp₂ : p ≤ p^2 := by simpa only [pow_two] using (le_mul_of_one_le_right hp₀ hp)
  have hK : K ≤ growth j*p^2 := (mul_le_mul_of_nonneg_left hT (hg j)).trans
    (mul_le_mul_of_nonneg_left hp₂ (hg j))
  have hKlo : Klo ≤ (2+α)*(growth j*p^2) := by
    have hα' : 2+α*p ≤ (2+α)*p := by
      calc
        _ ≤ 2*p+α*p := add_le_add (le_mul_of_one_le_right zero_le_two hp) le_rfl
        _ = _ := (add_mul _ _ _).symm
    calc
      _ ≤ (growth j*p)*((2+α)*p) :=
        mul_le_mul (mul_le_mul hgm hT (Real.sqrt_nonneg _) (hg j)) hα'
          (by positivity) (by positivity)
      _ = _ := by ring
  have hTwo : 2 ≤ 2*(growth j*p^2) :=
    le_mul_of_one_le_right zero_le_two (one_le_mul_of_one_le_of_one_le (hg₁ j) (one_le_pow₀ hp))
  have hTotal : 2+K+Klo ≤ (5+α)*(growth j*p^2) := by
    calc
      _ ≤ 2*(growth j*p^2)+growth j*p^2+(2+α)*(growth j*p^2) :=
        add_le_add (add_le_add hTwo hK) hKlo
      _ = _ := by ring
  have hA' : 1+A ≤ 2*p := by linarith only [hp,hAL]
  have hH : H ≤ 24*D^2*q*p^2 := by
    calc
      _ ≤ 6*(D*(2:ℝ)^(9*j^2))^2*(2*p)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hA' 2) (by positivity)
      _ = _ := by
        dsimp only [q]
        rw [mul_pow,← pow_mul,show (9*j^2)*2 = 18*j^2 from by ring,mul_pow]
        norm_num
        ring
  have hQ : q ≤ Real.exp (18*((j:ℝ)+1)^2) := by
    have hTwoExp : (2:ℝ) ≤ Real.exp 1 := by simpa only [add_comm,one_add_one_eq_two] using Real.add_one_le_exp 1
    calc
      _ ≤ Real.exp 1^(18*j^2) := pow_le_pow_left₀ zero_le_two hTwoExp _
      _ = Real.exp (18*(j:ℝ)^2) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) 2) (by norm_num))
  have hH₀ : 0 ≤ H := by dsimp only [H]; positivity
  have hMain :
      (24*D^2*q*p^2)*((5+α)*(growth j*p^2)) =
        (24*D^2*(5+α))*P^(d*(j+1)^2+4*a₀)*(q*Real.exp ((d:ℝ)*((j:ℝ)+1)^5)) := by
    dsimp only [growth,p]
    rw [pow_add,show 4*a₀ = a₀*4 by omega,pow_mul P a₀ 4]
    ring
  calc
    _ ≤ (24*D^2*q*p^2)*((5+α)*(growth j*p^2)) :=
      mul_le_mul hH hTotal (by dsimp only [K,Klo]; positivity) (by positivity)
    _ = _ := hMain
    _ ≤ 24*D^2*(5+α)*P^(d*(j+1)^2+4*a₀)*
        (Real.exp (18*((j:ℝ)+1)^2)*Real.exp ((d:ℝ)*((j:ℝ)+1)^5)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (Real.exp_nonneg _)) (by positivity)
    _ = _ := by rw [← Real.exp_add,add_comm (18*((j:ℝ)+1)^2)]

end ChaplyginBlowup.Newton
