import ChaplyginBlowup.SoundProfileRecurrenceExponentialCost

/-! Pay the finite derivative shift sums used in the actual Gram,
transverse and leading-wave array estimates. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open Finset Ray

theorem profileTimeFactor_le_exp_of_le_exp {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hLU : L ≤ Real.exp U) (j : ℕ) :
    profileTimeFactor L j ≤ Real.exp ((j:ℝ)*U+2*(j:ℝ)^2) := by
  let M := max 1 L
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hF : 0 < profileTimeFactor M j := by
    unfold profileTimeFactor
    have hfac : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
    positivity
  have hLog : Real.log M ≤ U := by
    have h := Real.log_le_log hM (max_le (Real.one_le_exp hU) hLU)
    rwa [Real.log_exp] at h
  calc
    _ ≤ profileTimeFactor M j := by
      unfold profileTimeFactor
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL (le_max_right _ _) j) (sq_nonneg _)
    _ = Real.exp (Real.log (profileTimeFactor M j)) := (Real.exp_log hF).symm
    _ ≤ _ := Real.exp_le_exp.mpr ((profileTimeFactor_log_le hM j).trans
      (add_le_add (mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg _)) le_rfl))

/-- One finite sum with the shift of the source proof. The exponent is
linear in the common budget and polynomial in the retained time grade. -/
theorem profileDerivativeShiftSum_le_exp {C : ℕ → ℝ} {Cs A ρ U B : ℝ}
    (N p o : ℕ) (hp : p ≤ N) (ho : o ≤ 1) (hU : 1 ≤ U) (hCs : 0 ≤ Cs)
    (hAU : A ≤ U) (hρ : 0 ≤ ρ) (hρU : ρ ≤ Real.exp U)
    (hC : ∀ j ≤ p, C j ≤ Real.exp B) :
    let Q := (N:ℝ)+1
    let θ := (2*Q)⁻¹
    (∑ j ∈ range (p+1), C j*ρ^(j+o)*Real.exp (Cs*(1+A)*(1+(↑(j+o):ℝ))^16*(θ⁻¹)^15)) ≤
      Real.exp (B+Q*U+Cs*(2:ℝ)^32*Q^31*U+((p+1:ℕ):ℝ)) := by
  intro Q θ
  have hU₀ := zero_le_one.trans hU
  apply sum_range_le_exp_of_le_exp
  intro j hj
  have hjp := Nat.le_of_lt_succ hj
  have hjo : j+o ≤ N+1 := Nat.add_le_add (hjp.trans hp) ho
  have hjo' : ((j+o:ℕ):ℝ) ≤ Q := by dsimp only [Q]; exact_mod_cast hjo
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hρpow : ρ^(j+o) ≤ Real.exp (Q*U) := by
    calc
      _ ≤ (Real.exp U)^(j+o) := pow_le_pow_left₀ hρ hρU _
      _ = Real.exp (((j+o:ℕ):ℝ)*U) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hjo' hU₀)
  have hDegree : (1+((j+o:ℕ):ℝ))^16 ≤ (2*Q)^16 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hQ,hjo']) _
  have hShift : Cs*(1+A)*(1+((j+o:ℕ):ℝ))^16*(θ⁻¹)^15 ≤ Cs*(2:ℝ)^32*Q^31*U := by
    calc
      _ ≤ Cs*(2*U)*(2*Q)^16*(2*Q)^15 := by
        rw [show θ⁻¹ = 2*Q from inv_inv _]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hU,hAU]) hCs) hDegree
            (by positivity) (by positivity)) (by positivity)
      _ = _ := by ring
  rw [Real.exp_add,Real.exp_add]
  exact mul_le_mul (mul_le_mul (hC j hjp) hρpow (pow_nonneg hρ _) (Real.exp_nonneg _))
    (Real.exp_le_exp.mpr hShift) (Real.exp_nonneg _) (by positivity)

end ChaplyginBlowup.Acoustic
