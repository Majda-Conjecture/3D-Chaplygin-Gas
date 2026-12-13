import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Bound the explicit all-order off-shell coefficient using the fixed
low physical size of the current background. -/

noncomputable section

namespace ChaplyginBlowup.Newton

theorem offShellBackgroundCoefficient_le
    {P L Cr Cγ Ce : ℝ} (hP : 1 ≤ P) (hL : 0 ≤ L)
    (hCr : 0 ≤ Cr) (hCγ : 0 ≤ Cγ) (hCe : 0 ≤ Ce)
    (d n : ℕ) (hLo : L ≤ P^d) :
    let k := (2:ℝ)^(n+1)
    let A := Cr*(2:ℝ)^(7*(n+1))*(2:ℝ)^(4*(n+2)^3)*(2:ℝ)^(4*(n+2)^2)
    let B := Cγ*(2:ℝ)^(3*(n+1))*((2:ℝ)^(n+1)*(P^(4*(n+2))*
      Real.exp (8*((n:ℝ)+2)^3))*(3:ℝ)^(n+1))
    1+B*A*((1+k*L)*k*(1+L)+k*k*((2+L)*L))+Ce*k*k*A*(1+L) ≤
      (1+7*Cγ*Cr+2*Ce*Cr)*P^((8+2*d)*(n+1)^2)*Real.exp (127*((n:ℝ)+1)^3) := by
  intro k A B
  let p := P^d
  let s : ℝ := (n:ℝ)+1
  let E (c : ℝ) := Real.exp (c*s^3)
  have hp : 1 ≤ p := one_le_pow₀ hP
  have hs : 1 ≤ s := le_add_of_nonneg_left (by positivity)
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hPow (a b : ℕ) (h : a ≤ b) : s^a ≤ s^b := pow_le_pow_right₀ hs h
  have hTwo : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hThree : (3:ℝ) ≤ Real.exp 2 := by
    convert Real.add_one_le_exp (2:ℝ) using 1 <;> norm_num
  have h₂ (m : ℕ) : (2:ℝ)^m ≤ Real.exp (m:ℝ) := by
    calc
      _ ≤ Real.exp 1^m := pow_le_pow_left₀ zero_le_two hTwo m
      _ = _ := by rw [← Real.exp_nat_mul,mul_one]
  have h₃ (m : ℕ) : (3:ℝ)^m ≤ Real.exp (2*(m:ℝ)) := by
    calc
      _ ≤ Real.exp 2^m := pow_le_pow_left₀ (by norm_num) hThree m
      _ = _ := by rw [← Real.exp_nat_mul,mul_comm]
  have hLarge : (n:ℝ)+2 ≤ 2*s := by
    dsimp only [s]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hc₂ : ((n:ℝ)+2)^2 ≤ 4*s^3 := by
    calc
      _ ≤ (2*s)^2 := pow_le_pow_left₀ (by positivity) hLarge 2
      _ = 4*s^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPow 2 3 (by decide)) (by norm_num)
  have hc₃ : ((n:ℝ)+2)^3 ≤ 8*s^3 := by
    calc
      _ ≤ (2*s)^3 := pow_le_pow_left₀ (by positivity) hLarge 3
      _ = _ := by ring
  have hs₃ : s ≤ s^3 := by simpa only [pow_one] using hPow 1 3 (by decide)
  have hk : 1 ≤ k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hkE : k*k ≤ E 2 := by
    calc
      _ = (2:ℝ)^((n+1)*2) := by dsimp only [k]; rw [pow_mul,pow_two]
      _ ≤ Real.exp (((n+1)*2:ℕ):ℝ) := h₂ _
      _ ≤ _ := by apply Real.exp_le_exp.mpr; push_cast; change s*2 ≤ 2*s^3; linarith
  have hA : A ≤ Cr*E 55 := by
    dsimp only [A,E]
    calc
      _ ≤ Cr*Real.exp ((7*(n+1):ℕ):ℝ)*Real.exp ((4*(n+2)^3:ℕ):ℝ)*
          Real.exp ((4*(n+2)^2:ℕ):ℝ) := by gcongr <;> exact h₂ _
      _ = Cr*Real.exp (((7*(n+1):ℕ):ℝ)+((4*(n+2)^3:ℕ):ℝ)+((4*(n+2)^2:ℕ):ℝ)) := by
        simp only [Real.exp_add]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hCr
        apply Real.exp_le_exp.mpr
        push_cast
        change 7*s+4*((n:ℝ)+2)^3+4*((n:ℝ)+2)^2 ≤ 55*s^3
        linarith only [hs₃,hc₂,hc₃]
  have hB : B ≤ Cγ*P^(4*(n+2))*E 70 := by
    dsimp only [B,E]
    calc
      _ ≤ Cγ*Real.exp ((3*(n+1):ℕ):ℝ)*(Real.exp ((n+1:ℕ):ℝ)*
          (P^(4*(n+2))*Real.exp (8*((n:ℝ)+2)^3))*Real.exp (2*((n+1:ℕ):ℝ))) := by
        gcongr
        · exact h₂ _
        · exact h₂ _
        · exact h₃ _
      _ = Cγ*P^(4*(n+2))*(Real.exp ((3*(n+1):ℕ):ℝ)*Real.exp ((n+1:ℕ):ℝ)*
          Real.exp (8*((n:ℝ)+2)^3)*Real.exp (2*((n+1:ℕ):ℝ))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        push_cast
        change 3*s+s+8*((n:ℝ)+2)^3+2*s ≤ 70*s^3
        linarith only [hs₃,hc₃]
  have hB₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hA₀ : 0 ≤ A := by dsimp only [A]; positivity
  have hLp : 1+L ≤ 2*p := by linarith only [hp,hLo]
  have hkL : 1+k*L ≤ 2*(k*p) := by
    have h₁ : 1 ≤ k*p := one_le_mul_of_one_le_of_one_le hk hp
    have h₂' := mul_le_mul_of_nonneg_left hLo (zero_le_one.trans hk)
    linarith only [h₁,h₂']
  have hProd : (1+k*L)*k*(1+L)+k*k*((2+L)*L) ≤ 7*(k*k)*p^2 := by
    have hPL : 2+L ≤ 3*p := by linarith only [hp,hLo]
    calc
      _ ≤ (2*(k*p))*k*(2*p)+k*k*((3*p)*p) := by gcongr
      _ = _ := by ring
  have hPpow : P^(4*(n+2))*p^2 ≤ P^((8+2*d)*(n+1)^2) := by
    dsimp only [p]
    rw [← pow_mul,← pow_add]
    apply pow_le_pow_right₀ hP
    have hN : n+1 ≤ (n+1)^2 := by nlinarith only [Nat.zero_le n]
    calc
      _ ≤ 8*(n+1)+2*d := by omega
      _ ≤ 8*(n+1)^2+(2*d)*(n+1)^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left 8 hN) (Nat.le_mul_of_pos_right _ (by positivity))
      _ = _ := by ring
  have hpPow : p^2 ≤ P^((8+2*d)*(n+1)^2) :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP)).trans hPpow
  let M := P^((8+2*d)*(n+1)^2)*E 127
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (Real.one_le_exp (by positivity))
  have hMain : B*A*((1+k*L)*k*(1+L)+k*k*((2+L)*L)) ≤ 7*Cγ*Cr*M := by
    calc
      _ ≤ (Cγ*P^(4*(n+2))*E 70)*(Cr*E 55)*(7*E 2*p^2) := by
        gcongr
        exact hProd.trans (by gcongr)
      _ = 7*Cγ*Cr*((P^(4*(n+2))*p^2)*(E 70*E 55*E 2)) := by ring
      _ ≤ _ := by
        have he : E 70*E 55*E 2 = E 127 := by
          dsimp only [E]
          rw [← Real.exp_add,← Real.exp_add]
          congr 1
          ring
        rw [he]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPpow (Real.exp_nonneg _)) (by positivity)
  have hLast : Ce*k*k*A*(1+L) ≤ 2*Ce*Cr*M := by
    calc
      _ ≤ (Ce*E 2)*(Cr*E 55)*(2*p) := by
        rw [mul_assoc Ce k k]
        gcongr
      _ ≤ (Ce*E 2)*(Cr*E 55)*(2*p^2) := by
        have hp₂ : p ≤ p^2 := by simpa only [pow_one] using pow_le_pow_right₀ hp (show 1 ≤ 2 by decide)
        gcongr
      _ = 2*Ce*Cr*(p^2*(E 2*E 55)) := by ring
      _ ≤ _ := by
        have he : E 2*E 55 ≤ E 127 := by
          dsimp only [E]
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith only [pow_nonneg hs₀ 3]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hpPow he (by positivity) (by positivity)) (by positivity)
  calc
    _ ≤ M+7*Cγ*Cr*M+2*Ce*Cr*M := add_le_add (add_le_add hM hMain) hLast
    _ = _ := by dsimp only [M,E]; ring

end ChaplyginBlowup.Newton
