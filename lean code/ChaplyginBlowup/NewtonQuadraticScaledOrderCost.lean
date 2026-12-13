import ChaplyginBlowup.NewtonFiniteOrderLoss

/-! Absorb the actual product and Fourier conversion factors into the
finite-order exponent used by the manuscript's radius estimate. -/

noncomputable section

namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 14000000 in
theorem exists_newtonQuadraticScaledOrderCost {K : ℝ} (hK : 0 ≤ K) (b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G freq : ℝ}, 1 ≤ G → 1 ≤ freq → Real.log freq ≤ G → ∀ m : ℕ,
        let j := b+m
        K*freq^(b+j+1)*(2:ℝ)^(7*j+4*(j+1)^3+4*(j+1)^2+2) ≤
          Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6) := by
  let A : ℝ := (b:ℝ)+1
  let D := 7*A+4*A^3+4*A^2+2
  let C := K+2*A+D+1
  have hA : 1 ≤ A := by dsimp only [A]; linarith only [Nat.cast_nonneg (α := ℝ) b]
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨C,by dsimp only [C]; linarith only [hK,hA₀,hD],?_⟩
  intro G freq hG hf hLog m j
  let q := (m:ℝ)+1
  let L := 2*A*G*q^2
  let B := D*q^6
  have hq : 1 ≤ q := by dsimp only [q]; linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hq₆ : 1 ≤ q^6 := one_le_pow₀ hq
  have hj : (j:ℝ)+1 ≤ A*q := by
    dsimp only [A,j,q]
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) m)]
  have hJ : (j:ℝ) ≤ A*q := (le_add_of_nonneg_right zero_le_one).trans hj
  have hJ₀ : 0 ≤ (j:ℝ)+1 := by positivity
  have hCube : ((j:ℝ)+1)^3 ≤ A^3*q^6 := by
    refine (pow_le_pow_left₀ hJ₀ hj 3).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity)
  have hSq : ((j:ℝ)+1)^2 ≤ A^2*q^6 := by
    refine (pow_le_pow_left₀ hJ₀ hj 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by positivity)
  have hLin : (j:ℝ) ≤ A*q^6 := hJ.trans
    (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using pow_le_pow_right₀ hq (by decide : 1 ≤ 6)) hA₀)
  let e := 7*j+4*(j+1)^3+4*(j+1)^2+2
  have he : (e:ℝ) ≤ B := by
    dsimp only [e,B,D]
    push_cast
    nlinarith only [hLin,hCube,hSq,hq₆]
  let d := b+j+1
  have hd : (d:ℝ) ≤ 2*A*q^2 := by
    have hd₀ : (d:ℝ) ≤ 2*A*q := by
      dsimp only [d,j,A,q]
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) m,mul_nonneg (Nat.cast_nonneg (α := ℝ) b)
        (Nat.cast_nonneg (α := ℝ) m)]
    refine hd₀.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [pow_one] using pow_le_pow_right₀ hq (by decide : 1 ≤ 2)
  have hFreq : freq^d ≤ Real.exp L := by
    have hID : freq^d = Real.exp ((d:ℝ)*Real.log freq) := by
      rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hf)]
    rw [hID]
    apply Real.exp_le_exp.mpr
    have h : (d:ℝ)*Real.log freq ≤ (2*A*q^2)*G :=
      mul_le_mul hd hLog (Real.log_nonneg hf) (by positivity)
    exact h.trans_eq (by dsimp only [L]; ring)
  have hPower : (2:ℝ)^e ≤ Real.exp B := by
    have hTwo : (2:ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1:ℝ)
    calc
      _ ≤ (Real.exp 1)^e := pow_le_pow_left₀ (by norm_num) hTwo e
      _ = Real.exp (e:ℝ) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr he
  have hKexp : K ≤ Real.exp K := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp K)
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hCA : 2*A ≤ C := by dsimp only [C,D]; nlinarith only [hK,hA₀,pow_nonneg hA₀ 3,sq_nonneg A]
  have hCD : K+D ≤ C := by dsimp only [C]; linarith only [hA₀]
  have hTotal : K+L+B ≤ (C*G*q^2+C*q^6) := by
    have hConst : K ≤ K*q^6 := le_mul_of_one_le_right hK hq₆
    have hL : L ≤ C*G*q^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA hG₀) (sq_nonneg _)
    have hB : K*q^6+B ≤ C*q^6 := by
      rw [show K*q^6+B = (K+D)*q^6 by dsimp only [B]; ring]
      exact mul_le_mul_of_nonneg_right hCD (pow_nonneg hq₀ _)
    linarith only [hConst,hL,hB]
  calc
    _ ≤ Real.exp K*Real.exp L*Real.exp B :=
      mul_le_mul (mul_le_mul hKexp hFreq (pow_nonneg (zero_lt_one.trans_le hf).le _)
        (Real.exp_nonneg _)) hPower (by positivity) (by positivity)
    _ = Real.exp (K+L+B) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr hTotal

end ChaplyginBlowup.Newton
