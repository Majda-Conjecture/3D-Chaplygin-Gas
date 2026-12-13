import ChaplyginBlowup.CompleteFlowOrderCost

/-! The counted weighted displacement estimate has the same
finite-order growth, with the actual weight and distortion costs. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 18500000 in
theorem completeFlow_weighted_orderCost {T K L P w R δ : ℝ} (hT : 0 ≤ T)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hP : 2 ≤ P) (hw : 0 ≤ w) (hw' : w ≤ (3:ℝ)/2)
    (hR : 1 ≤ R) (hδ : 0 ≤ δ) (a r : ℕ) (hr : 2 ≤ r)
    (hTa : 1+T ≤ P^a) (hKa : K ≤ P^a) (hLa : L ≤ P^a) (hDisp : 1+δ/R ≤ P^a) :
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    let m := r-1
    let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
    let E := (1+T)*L*(D*(3:ℝ)^m)^(r+1)*(2*(m:ℝ)+|w|/R)^((m:ℝ)^2/2)
    let J := ((1+δ/R)^(2*w)*(6*K^6))^(1/2:ℝ)
    (2*((N:ℝ)+1)*E)^r*J*(1+K^2)^(2*r) ≤
      P^((6*a+3)*(r+1)+2*a)*Real.exp ((9+Real.log D)*((r:ℝ)+1)^4) := by
  intro D m N E J
  let E₀ := (1+T)*L*(D*(3:ℝ)^m)^(r+1)*(2*(m:ℝ))^((m:ℝ)^2/2)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp only [m]; omega)
  have hmr : (m:ℝ) ≤ r := by exact_mod_cast (Nat.sub_le r 1)
  have hP₀ := zero_le_two.trans hP
  have hD₀ := zero_le_one.trans hD
  have hR₀ := zero_lt_one.trans_le hR
  have hBase : 1 ≤ 1+δ/R := le_add_of_nonneg_right (div_nonneg hδ hR₀.le)
  have hWeight : |w|/R ≤ 2*(m:ℝ) := by
    rw [abs_of_nonneg hw]
    have hwu := div_le_self hw hR
    linarith only [hwu,hw',hm]
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hE₁ : 0 ≤ E := by dsimp only [E]; positivity
  let U := (2:ℝ)^((m:ℝ)^2/2)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hE : E ≤ E₀*U := by
    have hPow : (2*(m:ℝ)+|w|/R)^((m:ℝ)^2/2) ≤ (2*(m:ℝ)*2)^((m:ℝ)^2/2) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hWeight]) (by positivity)
    rw [Real.mul_rpow (by positivity) (by norm_num)] at hPow
    exact (mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ (1+T)*L*(D*(3:ℝ)^m)^(r+1))).trans_eq
      (by dsimp only [E₀,U]; ring)
  have hJ : J ≤ P^(2*a)*Real.sqrt (6*K^6) := by
    dsimp only [J]
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (zero_le_one.trans hBase),
      show 2*w*(1/2:ℝ) = w by ring,← Real.sqrt_eq_rpow]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (1+δ/R)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hBase (by linarith only [hw'])
      _ = (1+δ/R)^2 := by norm_num
      _ ≤ (P^a)^2 := pow_le_pow_left₀ (zero_le_one.trans hBase) hDisp _
      _ = _ := by rw [← pow_mul,Nat.mul_comm a 2]
  have hJ₀ : 0 ≤ J := by dsimp only [J]; positivity
  have hUP : U^r ≤ Real.exp (((r:ℝ)+1)^4) := by
    have hLog : Real.log (2:ℝ) ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hLog₀ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg one_le_two
    have hp : (m:ℝ)^2/2 ≤ ((r:ℝ)+1)^2 := by
      have hSquare := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m)
        (hmr.trans (le_add_of_nonneg_right zero_le_one)) 2
      linarith only [hSquare,sq_nonneg (m:ℝ)]
    have hr₁ : (1:ℝ) ≤ (r:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg r)
    have hr₂ : (r:ℝ) ≤ ((r:ℝ)+1)^2 := (le_add_of_nonneg_right zero_le_one).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hr₁ (show 1 ≤ (2:ℕ) by decide))
    dsimp only [U]
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (r:ℝ)*((m:ℝ)^2/2) := mul_le_mul_of_nonneg_left (by nlinarith only [hLog,sq_nonneg (m:ℝ)]) (Nat.cast_nonneg _)
      _ ≤ (((r:ℝ)+1)^2)*((r:ℝ)+1)^2 := mul_le_mul hr₂ hp (by positivity) (by positivity)
      _ = _ := by ring
  let F := (2*((N:ℝ)+1)*E₀)^r*Real.sqrt (6*K^6)*(1+K^2)^(2*r)
  have hUnweighted : F ≤ P^((6*a+3)*(r+1))*Real.exp ((8+Real.log D)*((r:ℝ)+1)^4) :=
    completeFlow_unweighted_orderCost hT hK hL hP a r hTa hKa hLa
  have hPart : (2*((N:ℝ)+1)*E)^r ≤ (2*((N:ℝ)+1)*E₀)^r*U^r := by
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hE (by positivity)) r).trans_eq ?_
    rw [← mul_assoc,mul_pow]
  calc
    _ ≤ ((2*((N:ℝ)+1)*E₀)^r*U^r)*(P^(2*a)*Real.sqrt (6*K^6))*(1+K^2)^(2*r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hPart hJ hJ₀ (by positivity)) (by positivity)
    _ = F*(U^r)*(P^(2*a)) := by dsimp only [F]; ring
    _ ≤ (P^((6*a+3)*(r+1))*Real.exp ((8+Real.log D)*((r:ℝ)+1)^4))*
        Real.exp (((r:ℝ)+1)^4)*(P^(2*a)) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hUnweighted hUP (pow_nonneg hU _) (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_add, show (9+Real.log D)*((r:ℝ)+1)^4 =
        (8+Real.log D)*((r:ℝ)+1)^4+((r:ℝ)+1)^4 by ring, Real.exp_add]
      ring

end ChaplyginBlowup.Acoustic
