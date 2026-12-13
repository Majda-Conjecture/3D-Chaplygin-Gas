import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The displacement estimate at order zero is kept on the same closed
time window and the same weighted physical measure as the positive orders. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem closedFlow_zeroDisplacementCost_le_exp
    {T a C G D K M : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2)
    (hC : 1 ≤ C) (hG : 1 ≤ G) (hD : 1 ≤ D) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hTexp : T ≤ Real.exp (C*G)) (hDexp : D ≤ Real.exp (C*G))
    (hKexp : K ≤ Real.exp (C*G)) (hMexp : M ≤ Real.exp (C*G)) :
    T*((D^(2*a)*(6*K^6))^(1/2:ℝ)*M) ≤ Real.exp (16*C*G) := by
  let g := C*G
  let U := Real.exp g
  let J := D^(2*a)*(6*K^6)
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le hC hG
  have hJ₁ : 1 ≤ J := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD (by positivity))
    ((one_le_pow₀ hK : 1 ≤ K^6).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))
  have hJ : J ≤ 6*U^9 := by
    have hD₃ : D^(2*a) ≤ U^3 := by
      calc
        _ ≤ D^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by linarith only [ha'])
        _ = D^3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (zero_le_one.trans hD) hDexp _
    have hK₆ : K^6 ≤ U^6 := pow_le_pow_left₀ (zero_le_one.trans hK) hKexp _
    refine (mul_le_mul hD₃ (mul_le_mul_of_nonneg_left hK₆ (by norm_num)) (by positivity)
      (by positivity)).trans_eq ?_
    ring
  have hExp₆ : (6:ℝ) ≤ Real.exp (5*g) := by linarith only [hg,Real.add_one_le_exp (5*g)]
  have hExp₉ : Real.exp (9*g) = U^9 := by exact_mod_cast Real.exp_nat_mul g 9
  have hJexp : J ≤ Real.exp (14*g) := by
    refine hJ.trans ((mul_le_mul_of_nonneg_right hExp₆ (by positivity : 0 ≤ U^9)).trans_eq ?_)
    rw [← hExp₉,← Real.exp_add]
    congr 1
    ring
  have hS : J^(1/2:ℝ) ≤ Real.exp (14*g) :=
    ((Real.rpow_le_rpow_of_exponent_le hJ₁ (by norm_num : (1/2:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one J)).trans hJexp
  calc
    _ ≤ U*(Real.exp (14*g)*U) :=
      mul_le_mul hTexp (mul_le_mul hS hMexp hM (Real.exp_nonneg _)) (by positivity) (Real.exp_nonneg _)
    _ = _ := by dsimp only [U,g]; rw [← Real.exp_add,← Real.exp_add]; congr 1; ring

end ChaplyginBlowup.Acoustic
