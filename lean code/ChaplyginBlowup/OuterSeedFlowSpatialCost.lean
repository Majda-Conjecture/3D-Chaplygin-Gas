import ChaplyginBlowup.CompleteFlowOrderCost
import ChaplyginBlowup.OuterSeedFirstRayWeightedDisplacement

/-! Control the order dependence of the weighted displacement estimate
on the same original physical weight. -/

noncomputable section

open OrderedFinpartition

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

set_option maxHeartbeats 12000000 in
/-- Only one highest velocity norm occurs. The extra spatial weight
and time factors are paid by fixed powers of the low-order parameters. -/
theorem parentWeightedDisplacementCost_le
    {T K aw R H rv A P : ℝ} (hT : 0 ≤ T) (hK : 1 ≤ K) (haw : 0 ≤ aw)
    (haw' : aw ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hH : 1 ≤ H) (hrv : 1 ≤ rv)
    (hP : 2 ≤ P) (hTime : 1+T ≤ P) (hFlow : K ≤ P) (hSpeed : H ≤ P)
    (hLip : max 1 (H*weight 1 A rv) ≤ P) (r : ℕ) :
    let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
    parentWeightedDisplacementCost T K aw R H rv A r ≤
      P^(15*(r+1))*Real.exp ((9+Real.log D)*((r:ℝ)+1)^4)*weight r A rv := by
  intro D
  let L := max 1 (H*weight 1 A rv)
  let U := 1+H*T/R
  let m := r-1
  let C₁ := 2*(m:ℝ)+|aw|/R
  let E := (1+T)*L*(D*(3:ℝ)^m)^(r+1)*C₁^((m:ℝ)^2/2)
  let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
  let F := (2*((N:ℝ)+1)*E)^r*Real.sqrt (6*K^6)*(1+K^2)^(2*r)
  let x := (r:ℝ)+1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx₀ := zero_le_one.trans hx
  have hR₀ := zero_lt_one.trans_le hR
  have hK₀ := zero_le_one.trans hK
  have hH₀ := zero_le_one.trans hH
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_one.trans hP₁
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hLog : 0 ≤ Real.log D := Real.log_nonneg hD
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hRadial : C₁ ≤ ((r:ℝ)+2)^2 := by
    have hM : (m:ℝ) ≤ (r:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have hU : |aw|/R ≤ (3:ℝ)/2 := by
      rw [abs_of_nonneg haw]
      exact (div_le_self haw hR).trans haw'
    dsimp only [C₁]
    nlinarith only [hM,hU,Nat.cast_nonneg (α := ℝ) r,sq_nonneg (r:ℝ)]
  have hF : F ≤ P^(9*(r+1))*Real.exp ((8+Real.log D)*x^4) := calc
    _ ≤ P^(9*(r+1))*Real.exp ((8+Real.log D)*(x^3*max 1 (Real.log ((r:ℝ)+2)))) := by
      have h := completeFlow_orderCost_cubicLog_of_radial_le hT hK
        (show 1 ≤ L from le_max_left _ _) hP 1 r
        (by rwa [pow_one]) (by rwa [pow_one]) (by rwa [pow_one]) hC₁ hRadial
      exact h
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (flowLogCubic_le_fourth r) (by positivity))) (by positivity)
  have hU : 1 ≤ U := le_add_of_nonneg_right (div_nonneg (mul_nonneg hH₀ hT) hR₀.le)
  have hU₂ : U ≤ P^2 := calc
    _ ≤ 1+H*T := add_le_add le_rfl (div_le_self (mul_nonneg hH₀ hT) hR)
    _ ≤ (1+T)*H := by nlinarith only [hH]
    _ ≤ _ := by rw [pow_two]; exact mul_le_mul hTime hSpeed hH₀ hP₀
  have hCompare : U^aw ≤ P^4 := calc
    _ ≤ U^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hU (haw'.trans (by norm_num))
    _ ≤ (P^2)^2 := by rw [Real.rpow_two]; exact pow_le_pow_left₀ (zero_le_one.trans hU) hU₂ 2
    _ = _ := by rw [← pow_mul]
  have hTH : T*H ≤ P^2 := by
    rw [pow_two]
    exact mul_le_mul ((le_add_of_nonneg_left zero_le_one).trans hTime) hSpeed hH₀ hP₀
  have hOrder : (r:ℝ) ≤ Real.exp (x^4) := by
    have hrx : (r:ℝ) ≤ x := le_add_of_nonneg_right zero_le_one
    have hpow : x ≤ x^4 := by simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ 4 by decide)
    exact (hrx.trans hpow).trans (by linarith only [Real.add_one_le_exp (x^4)])
  have hWeight : 0 ≤ weight r A rv := by unfold weight; positivity
  have hSquare : (U^(2*aw)*(6*K^6))^(1/2:ℝ) = U^aw*Real.sqrt (6*K^6) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans hU) _) (by positivity),
      ← Real.rpow_mul (zero_le_one.trans hU), ← Real.sqrt_eq_rpow]
    have he : (2*aw)*(1/2:ℝ) = aw := by ring
    rw [he]
  have hCost : parentWeightedDisplacementCost T K aw R H rv A r =
      F*U^aw*(T*H)*((r:ℝ)*weight r A rv) := by
    unfold parentWeightedDisplacementCost
    change (2*((N:ℝ)+1)*((1+T)*L*
      ((max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖)^(r+1)*
        C₁^((m:ℝ)^2/2)))^r*(U^(2*aw)*(6*K^6))^(1/2:ℝ)*(1+K^2)^(2*r)*
          (T*(r:ℝ)*(H*weight r A rv)) = _
    rw [hSquare]
    have hEq : (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖ =
        D*(3:ℝ)^m := by dsimp only [D]; ring
    rw [hEq]
    dsimp only [F,E]
    ring
  rw [hCost]
  calc
    _ ≤ (P^(9*(r+1))*Real.exp ((8+Real.log D)*x^4))*P^4*P^2*
        (Real.exp (x^4)*weight r A rv) := by
      exact mul_le_mul
        (mul_le_mul
          (mul_le_mul hF hCompare (Real.rpow_nonneg (zero_le_one.trans hU) _) (by positivity))
          hTH (mul_nonneg hT hH₀) (by positivity))
        (mul_le_mul_of_nonneg_right hOrder hWeight) (by positivity) (by positivity)
    _ = P^(9*(r+1)+6)*Real.exp ((9+Real.log D)*x^4)*weight r A rv := by
      rw [show (9+Real.log D)*x^4 = (8+Real.log D)*x^4+x^4 by ring,Real.exp_add]
      simp only [pow_add]
      ring
    _ ≤ _ := by
      have hExp : 9*(r+1)+6 ≤ 15*(r+1) := by omega
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ hExp) (Real.exp_nonneg _)) hWeight

end ChaplyginBlowup.Seed
