import ChaplyginBlowup.NewtonFiniteOrderLoss

/-! Combine the actual Fourier conversion and physical coefficient cost
in the first finite-order estimate of Lemma 5.5. -/

noncomputable section

namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 5000000 in
theorem exists_newtonLinearScaledOrderCost {K L A B : ℝ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {G freq P : ℝ}, 1 ≤ G → 1 ≤ freq → 1 ≤ P →
        Real.log freq ≤ G → Real.log P ≤ L*G →
        ∀ m : ℕ, let j := b+m
          K*freq^(j+b+2)*Real.rpow P (A*((j:ℝ)+1)^2)*Real.exp (B*((j:ℝ)+1)^6) ≤
            Real.exp (C*G*((m:ℝ)+1)^2+C*((m:ℝ)+1)^6) := by
  let d : ℝ := (b:ℝ)+1
  let C := 1+K+2*d+A*d^2*L+B*d^6
  have hd : 1 ≤ d := by dsimp only [d]; linarith only [Nat.cast_nonneg (α := ℝ) b]
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hC₁ : 2*d+A*d^2*L ≤ C := by
    dsimp only [C]
    linarith only [hK,mul_nonneg hB (pow_nonneg hd₀ 6)]
  have hC₂ : K+B*d^6 ≤ C := by
    dsimp only [C]
    linarith only [hd,mul_nonneg (mul_nonneg hA (pow_nonneg hd₀ 2)) hL]
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith only [hd,hK,mul_nonneg (mul_nonneg hA (pow_nonneg hd₀ 2)) hL,
      mul_nonneg hB (pow_nonneg hd₀ 6)]
  refine ⟨C,hC,?_⟩
  intro G freq P hG hf hP hLog hLogP m j
  let q : ℝ := (m:ℝ)+1
  have hq : 1 ≤ q := by dsimp only [q]; linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have hq₆ : 1 ≤ q^6 := one_le_pow₀ hq
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hj : 0 ≤ (j:ℝ)+1 := by positivity
  have hjq : (j:ℝ)+1 ≤ d*q := by
    dsimp only [j,d,q]
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) m)]
  have hCast : (j:ℝ)+(b:ℝ)+2 ≤ 2*d*q^2 := by
    have hb' : d ≤ d*q := le_mul_of_one_le_right hd₀ hq
    have hq' : q ≤ q^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq) hq₀]
    nlinarith only [hjq,hb',mul_le_mul_of_nonneg_left hq' hd₀]
  have hLogFreq : (j:ℝ)+b+2 ≥ 0 := by positivity
  have hFreq := (mul_le_mul_of_nonneg_left hLog hLogFreq).trans
    (mul_le_mul_of_nonneg_right hCast hG₀)
  have hPexp : Real.log P*(A*((j:ℝ)+1)^2) ≤ (A*d^2*L)*G*q^2 := calc
    _ ≤ (L*G)*(A*((j:ℝ)+1)^2) :=
      mul_le_mul_of_nonneg_right hLogP (mul_nonneg hA (sq_nonneg _))
    _ ≤ (L*G)*(A*(d*q)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj hjq 2) hA)
        (mul_nonneg hL hG₀)
    _ = _ := by ring
  have hBexp : B*((j:ℝ)+1)^6 ≤ (B*d^6)*q^6 := by
    calc
      _ ≤ B*(d*q)^6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj hjq 6) hB
      _ = _ := by rw [mul_pow,mul_assoc]
  have hKexp : K ≤ Real.exp K := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp K)
  calc
    _ ≤ Real.exp K*freq^(j+b+2)*Real.rpow P (A*((j:ℝ)+1)^2)*Real.exp (B*((j:ℝ)+1)^6) := by
      gcongr
      exact Real.rpow_nonneg (zero_le_one.trans hP) _
    _ = Real.exp (K+(((j:ℝ)+b+2)*Real.log freq)+Real.log P*(A*((j:ℝ)+1)^2)+
        B*((j:ℝ)+1)^6) := by
      have hPow : freq^(j+b+2) = Real.exp (((j+b+2 : ℕ):ℝ)*Real.log freq) := by
        rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le hf)]
      have hRPow : Real.rpow P (A*((j:ℝ)+1)^2) = Real.exp (Real.log P*(A*((j:ℝ)+1)^2)) :=
        Real.rpow_def_of_pos (zero_lt_one.trans_le hP) _
      rw [hPow,hRPow,← Real.exp_add,← Real.exp_add,← Real.exp_add]
      push_cast
      rfl
    _ ≤ Real.exp (C*G*q^2+C*q^6) := by
      apply Real.exp_le_exp.mpr
      have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hG₀) (sq_nonneg q)
      have h₂ := mul_le_mul_of_nonneg_right hC₂ (pow_nonneg hq₀ 6)
      have h₃ := le_mul_of_one_le_right hK hq₆
      nlinarith only [hFreq,hPexp,hBexp,h₁,h₂,h₃]

end ChaplyginBlowup.Newton
