import ChaplyginBlowup.SoundProfileAdvanceEnvelope
import ChaplyginBlowup.SoundProfileTransversePolynomialCost

/-! The logarithmic prefactor and the derivative exponent in the finite
induction use separate background quantities. The polynomial covers the
mean, the transverse solve, then the longitudinal solve at the same step. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

/-- The polynomial-scale constant obtained by composing the actual three
successive prefactor payments. -/
def soundProfileStepLogConstant (Cmean Ctrans Clong Cs : ℝ) : ℝ :=
  735*(Clong+14+Cs*(2:ℝ)^32)*Ctrans*(55*Cmean)

theorem soundProfileStep_logBudget_chain {Cmean Ctrans Clong Cs U : ℝ} (hMean : 1 ≤ Cmean)
    (hTrans : 1 ≤ Ctrans) (hLong : 1 ≤ Clong) (hCs : 0 ≤ Cs) (hU : 1 ≤ U)
    (N n q : ℕ) (hn : n ≤ N) (hq : q ≤ N) :
    let Q := (N:ℝ)+1
    let Um := 55*Cmean*Q^3*U
    let Ut := Ctrans*Q^82*Um
    let Up := soundProfileStepLogConstant Cmean Ctrans Clong Cs*Q^101*U
    U ≤ Um ∧ Um ≤ Ut ∧ Ut ≤ Up ∧
    Cmean*((q:ℝ)+1)^2*((50+3*((q-1:ℕ):ℝ)+2*(n:ℝ))*U) ≤ Um ∧
    (Clong+14+Cs*(2:ℝ)^32*Q^15)*((240+2*(n:ℝ)+3*((q:ℝ)+1))*(3*Ut)) ≤ Up ∧
    (Clong+9)*((240+2*(n:ℝ)+3*((q:ℝ)+1))*(3*Ut)) ≤ Up := by
  intro Q Um Ut Up
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQ₀ := zero_le_one.trans hQ
  have hqQ : (q:ℝ)+1 ≤ Q := add_le_add (show (q:ℝ) ≤ N by exact_mod_cast hq) le_rfl
  have hqQ' : ((q-1:ℕ):ℝ) ≤ Q := (show ((q-1:ℕ):ℝ) ≤ q by exact_mod_cast Nat.sub_le q 1).trans
    ((le_add_of_nonneg_right zero_le_one).trans hqQ)
  have hnQ : (n:ℝ) ≤ Q := (show (n:ℝ) ≤ N by exact_mod_cast hn).trans (le_add_of_nonneg_right zero_le_one)
  have hU₀ := zero_le_one.trans hU
  have hM : U ≤ Um := le_mul_of_one_le_left hU₀
    (one_le_mul_of_one_le_of_one_le ((one_le_mul_of_one_le_of_one_le (by norm_num) hMean)) (one_le_pow₀ hQ))
  have hT : Um ≤ Ut := le_mul_of_one_le_left (hU₀.trans hM)
    (one_le_mul_of_one_le_of_one_le hTrans (one_le_pow₀ hQ))
  have hUt := hU₀.trans (hM.trans hT)
  let A := Clong+14+Cs*(2:ℝ)^32
  have hA : 1 ≤ A := by
    have h := mul_nonneg hCs (show 0 ≤ (2:ℝ)^32 by positivity)
    dsimp only [A]
    linarith only [hLong,h]
  have hPU : 735*A*Q^16*Ut = Up := by dsimp only [Up,soundProfileStepLogConstant,A,Ut,Um]; ring
  have hP : Ut ≤ Up := by
    rw [← hPU]
    exact le_mul_of_one_le_left hUt
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hA) (one_le_pow₀ hQ))
  have hm : 50+3*((q-1:ℕ):ℝ)+2*(n:ℝ) ≤ 55*Q := by linarith only [hQ,hqQ',hnQ]
  have hM' : Cmean*((q:ℝ)+1)^2*((50+3*((q-1:ℕ):ℝ)+2*(n:ℝ))*U) ≤ Um := by
    calc
      _ ≤ (Cmean*Q^2)*((55*Q)*U) := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqQ _) (zero_le_one.trans hMean))
        (mul_le_mul_of_nonneg_right hm hU₀) (by positivity) (by positivity [zero_le_one.trans hMean])
      _ = Um := by dsimp only [Um]; ring
  have hS : (240+2*(n:ℝ)+3*((q:ℝ)+1))*(3*Ut) ≤ (245*Q)*(3*Ut) :=
    mul_le_mul_of_nonneg_right (by linarith only [hQ,hnQ,hqQ]) (by positivity)
  have hC : Clong+14+Cs*(2:ℝ)^32*Q^15 ≤ A*Q^15 := by
    have hh : Clong+14 ≤ (Clong+14)*Q^15 := le_mul_of_one_le_right
      (by positivity [zero_le_one.trans hLong]) (one_le_pow₀ hQ)
    calc
      _ ≤ (Clong+14)*Q^15+Cs*(2:ℝ)^32*Q^15 := add_le_add hh le_rfl
      _ = A*Q^15 := by dsimp only [A]; ring
  have hR : Clong+9 ≤ A*Q^15 := by
    have hcs := mul_nonneg hCs (show 0 ≤ (2:ℝ)^32 by positivity)
    exact (show Clong+9 ≤ A by dsimp only [A]; linarith only [hcs]).trans
      (le_mul_of_one_le_right (zero_le_one.trans hA) (one_le_pow₀ hQ))
  have hPay {D : ℝ} (hD : D ≤ A*Q^15) : D*((240+2*(n:ℝ)+3*((q:ℝ)+1))*(3*Ut)) ≤ Up := by
    calc
      _ ≤ (A*Q^15)*((245*Q)*(3*Ut)) := mul_le_mul hD hS (by positivity) (by positivity [zero_le_one.trans hA])
      _ = _ := by rw [← hPU]; ring
  exact ⟨hM,hT,hP,hM',hPay hC,hPay hR⟩

theorem soundProfileStep_derivativeBudget_chain {UA Amean Atrans Along Cmean : ℝ} (N q : ℕ) (hq : q ≤ N)
    (hUA : 1 ≤ UA) (hCmean : 1 ≤ Cmean) (hAmean : 1+Amean ≤ Cmean*UA)
    (hAtrans : 1+Atrans ≤ ((q:ℝ)+1)*((Cmean*UA)*Real.exp 1))
    (hAlong : 1+Along ≤ 2*((N:ℝ)+1)*((Cmean*UA)*Real.exp 1)) :
    let Q := (N:ℝ)+1
    let V := 2*Q*((Cmean*UA)*Real.exp 1)
    UA ≤ V ∧ 1+Amean ≤ V ∧ 1+Atrans ≤ V ∧ 1+Along ≤ V := by
  intro Q V
  have hQ : 1 ≤ Q := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have hQ₂ : Q ≤ 2*Q := le_mul_of_one_le_left (zero_le_one.trans hQ) one_le_two
  have hMean := (le_mul_of_one_le_left (zero_le_one.trans hUA) hCmean)
  have hExp : Cmean*UA ≤ (Cmean*UA)*Real.exp 1 :=
    le_mul_of_one_le_right (zero_le_one.trans (hUA.trans hMean)) (Real.one_le_exp zero_le_one)
  have hbase : (Cmean*UA)*Real.exp 1 ≤ V := le_mul_of_one_le_left
    (zero_le_one.trans (hUA.trans (hMean.trans hExp))) (hQ.trans hQ₂)
  have hqQ : (q:ℝ)+1 ≤ Q := add_le_add (show (q:ℝ) ≤ N by exact_mod_cast hq) le_rfl
  exact ⟨hMean.trans (hExp.trans hbase),hAmean.trans (hExp.trans hbase),hAtrans.trans
    (mul_le_mul_of_nonneg_right (hqQ.trans hQ₂) (zero_le_one.trans (hUA.trans (hMean.trans hExp)))),hAlong⟩

end ChaplyginBlowup.Acoustic
