import ChaplyginBlowup.DerivativeWeight
import Mathlib.Tactic

/-! Converting the scaled sound jets to physical derivatives preserves
the manuscript's factorial and order-sixteen class. -/

noncomputable section

namespace ChaplyginBlowup.Newton

set_option maxHeartbeats 8000000 in
theorem exists_physicalDerivativeClass_of_Newton_order_weights {D B : ℝ}
    (hD : 0 < D) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {freq G M : ℝ},
      1 ≤ freq → 1 ≤ G → Real.log freq ≤ G → 0 ≤ M → M ≤ 2*Real.exp (B*G) →
      ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ C*G ∧
        ∀ m : ℕ, (2:ℝ)^(m+4*(m+1)^3)*(D*(freq^(m+4)*(M*DerivativeWeight.weight m ((3/2:ℝ)*G) freq))) ≤
          H*K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16) := by
  let D₀ := max 1 (32*D)
  let Ch := B+4+Real.log D₀
  let C := Ch+2+3/2+33*Real.log 2
  have hD₀ : 1 ≤ D₀ := le_max_left _ _
  have hlogD : 0 ≤ Real.log D₀ := Real.log_nonneg hD₀
  have hlog₂ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hCh : 0 ≤ Ch := by dsimp only [Ch]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro freq G M hf hG hlogf hM hMUp
  let s : ℝ := (3/2)*G
  let K := freq^2
  let H := Real.exp (Ch*G)
  let A := s+33*Real.log 2
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hFreq : 0 < freq := zero_lt_one.trans_le hf
  have hH : 1 ≤ H := Real.one_le_exp (mul_nonneg hCh hG₀)
  have hK : 1 ≤ K := one_le_pow₀ hf
  have hA : 0 ≤ A := by dsimp only [A,s]; positivity
  have hLgK : Real.log K ≤ 2*G := by
    change Real.log (freq^2) ≤ _
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left hlogf zero_le_two
  have hLg : Real.log H+Real.log K+A ≤ C*G := by
    dsimp only [H,A,s,C]
    rw [Real.log_exp]
    have hAbsorb := mul_le_mul_of_nonneg_left hG (mul_nonneg (by norm_num : (0:ℝ) ≤ 33) hlog₂)
    linarith only [hLgK,hAbsorb]
  have hFreqFour : freq^4 ≤ Real.exp (4*G) := by
    rw [← Real.exp_log hFreq,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlogf (by norm_num))
  have hDexp : D₀ ≤ Real.exp (Real.log D₀*G) :=
    (Real.exp_log (zero_lt_one.trans_le hD₀)).symm.le.trans
      (Real.exp_le_exp.mpr (le_mul_of_one_le_right hlogD hG))
  have hFront : (2:ℝ)^4*D*freq^4*M ≤ H := calc
    _ ≤ (32*D)*(Real.exp (4*G)*Real.exp (B*G)) := by
      have h := mul_le_mul hFreqFour hMUp hM (Real.exp_nonneg _)
      calc
        _ = ((2:ℝ)^4*D)*(freq^4*M) := by ring
        _ ≤ ((2:ℝ)^4*D)*(Real.exp (4*G)*(2*Real.exp (B*G))) :=
          mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg (by norm_num) 4) hD.le)
        _ = _ := by ring
    _ ≤ D₀*(Real.exp (4*G)*Real.exp (B*G)) := by
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ Real.exp (Real.log D₀*G)*(Real.exp (4*G)*Real.exp (B*G)) := by
      exact mul_le_mul_of_nonneg_right hDexp (by positivity)
    _ = H := by rw [← Real.exp_add,← Real.exp_add]; congr 1; dsimp only [Ch,H]; ring
  refine ⟨H,K,A,hH,hK,hA,hLg,?_⟩
  intro m
  have hm : m+4*(m+1)^3 ≤ 4+33*m^16 := by
    by_cases h : m = 0
    · simp [h]
    have hm₁ : 1 ≤ m := by omega
    have hPow : (m+1)^3 ≤ 8*m^16 := calc
      _ ≤ (2*m)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*m^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right hm₁ (by decide))
    have hmPow : m ≤ m^16 := by simpa only [pow_one] using Nat.pow_le_pow_right hm₁ (show 1 ≤ 16 by decide)
    omega
  have hTwo : (2:ℝ)^(m+4*(m+1)^3) ≤ (2:ℝ)^4*Real.exp ((33*Real.log 2)*(m:ℝ)^16) := by
    refine (pow_le_pow_right₀ (by norm_num) hm).trans_eq ?_
    rw [pow_add]
    congr 1
    rw [← Real.exp_log (by norm_num : 0 < (2:ℝ)),← Real.exp_nat_mul,Real.log_exp]
    push_cast
    congr 1
    ring
  calc
    _ ≤ ((2:ℝ)^4*Real.exp ((33*Real.log 2)*(m:ℝ)^16))*
          (D*(freq^(m+4)*(M*DerivativeWeight.weight m s freq))) :=
      mul_le_mul_of_nonneg_right hTwo (by unfold DerivativeWeight.weight; positivity)
    _ = ((2:ℝ)^4*D*freq^4*M)*(K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16)) := by
      dsimp only [K,A,DerivativeWeight.weight]
      rw [add_mul,Real.exp_add,← pow_mul freq 2 m,pow_add freq m 4,
        show 2*m = m+m by omega,pow_add freq m m]
      ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hFront (show 0 ≤ K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16) by positivity)
      simpa only [mul_assoc] using h

end ChaplyginBlowup.Newton
