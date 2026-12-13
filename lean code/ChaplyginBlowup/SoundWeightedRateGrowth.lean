import ChaplyginBlowup.SoundWeightedRateTame
import ChaplyginBlowup.ConjugatingSpatialDerivativeBudget

/-! Bound the explicit finite product constants by a single exponential
in the order, with one high background factor. -/

noncomputable section

open ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 20500000 in
theorem soundWeightedRateBudget_le {a R C F Z₀ Z₁ U₀ U₁ : ℝ}
    (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hF : 0 ≤ F) (hZ₀ : 0 ≤ Z₀) (hZ₁ : 0 ≤ Z₁) (hU₀ : 0 ≤ U₀) (hU₁ : 0 ≤ U₁)
    {b n : ℕ} (hb : b ≤ n) (base : AcousticFibre) (hBase : ‖base‖ ≤ 1) :
    let P (i : Fin 3) := soundPrincipal (axis i)
    let D (m : ℕ) := (2:ℝ)^m*(1+(2:ℝ)^(2*m)*(|a| * R⁻¹*(2:ℝ)^((m+1)^2)))
    (2:ℝ)^n*(F+(2:ℝ)^n*∑ i : Fin 3,
      ((2:ℝ)^n*(‖P i base‖*(D n*U₁))+
        (2:ℝ)^(2*n)*C*‖P i‖*max (Z₁*(D b*U₀)) (Z₀*(D n*U₁))+
        (2:ℝ)^(2*n)*C*‖(P i).flip‖*max (Z₁*U₀) (Z₀*U₁))) ≤
      (12*(C+1))*(2:ℝ)^(8*(n+1)^2)*(F+(1+Z₀)*U₁+Z₁*U₀) := by
  intro P D
  let X := (2:ℝ)^n
  let M := (2:ℝ)^(4*(n+1)^2)
  let L := F+(1+Z₀)*U₁+Z₁*U₀
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hX₁ : 1 ≤ X := by
    simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le n)
  have hM₁ : 1 ≤ M := by
    simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.zero_le (4*(n+1)^2))
  have hn : D n ≤ M := conjugatingSpatialDerivativeFactor_le_pow ha hR n
  have hb' : D b ≤ M := (conjugatingSpatialDerivativeFactor_le_pow ha hR b).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hb) _)))
  have hD (m : ℕ) : 0 ≤ D m := by dsimp only [D]; positivity
  have hUL : U₁ ≤ L := by
    dsimp only [L]
    nlinarith only [hF,mul_nonneg hZ₀ hU₁,mul_nonneg hZ₁ hU₀]
  have hZL : Z₀*U₁ ≤ L := by
    dsimp only [L]
    nlinarith only [hF,hU₁,mul_nonneg hZ₁ hU₀]
  have hHL : Z₁*U₀ ≤ L := by
    dsimp only [L]
    nlinarith only [hF,hU₁,mul_nonneg hZ₀ hU₁]
  have hFL : F ≤ L := by
    dsimp only [L]
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ (1+Z₀)*U₁)).trans
      (le_add_of_nonneg_right (mul_nonneg hZ₁ hU₀))
  have hMaxD : max (Z₁*(D b*U₀)) (Z₀*(D n*U₁)) ≤ M*L := by
    apply max_le_iff.mpr
    constructor
    · rw [show Z₁*(D b*U₀) = D b*(Z₁*U₀) by ring]
      exact mul_le_mul hb' hHL (mul_nonneg hZ₁ hU₀) (zero_le_one.trans hM₁)
    · rw [show Z₀*(D n*U₁) = D n*(Z₀*U₁) by ring]
      exact mul_le_mul hn hZL (mul_nonneg hZ₀ hU₁) (zero_le_one.trans hM₁)
  have hMax : max (Z₁*U₀) (Z₀*U₁) ≤ M*L :=
    (max_le hHL hZL).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM₁ hL)
  have hXsq : X ≤ X^2 := by
    calc
      X = X*1 := (mul_one _).symm
      _ ≤ X*X := mul_le_mul_of_nonneg_left hX₁ (zero_le_one.trans hX₁)
      _ = _ := (pow_two X).symm
  let B (i : Fin 3) :=
    X*(‖P i base‖*(D n*U₁))+X^2*C*‖P i‖*max (Z₁*(D b*U₀)) (Z₀*(D n*U₁))+
      X^2*C*‖(P i).flip‖*max (Z₁*U₀) (Z₀*U₁)
  have hB (i : Fin 3) : B i ≤ (2+4*C)*X^2*M*L := by
    have hAxis : ‖axis i‖ = 1 := by simp [axis]
    have hP : ‖P i‖ ≤ 2 := by simpa only [P,hAxis,mul_one] using soundPrincipal_norm_le (axis i)
    have hFlip : ‖(P i).flip‖ ≤ 2 := (opNorm_flip _).le.trans hP
    have hPbase : ‖P i base‖ ≤ 2 := ((P i).le_opNorm base).trans
      (by simpa only [mul_one] using mul_le_mul hP hBase (norm_nonneg _) (by norm_num))
    have hJ : D n*U₁ ≤ M*L := mul_le_mul hn hUL hU₁ (zero_le_one.trans hM₁)
    have hOne : X*(‖P i base‖*(D n*U₁)) ≤ X^2*(2*(M*L)) :=
      mul_le_mul hXsq (mul_le_mul hPbase hJ (mul_nonneg (hD n) hU₁) (by norm_num)) (by positivity) (by positivity)
    have hTwo : X^2*C*‖P i‖*max (Z₁*(D b*U₀)) (Z₀*(D n*U₁)) ≤ X^2*C*2*(M*L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hMaxD (by positivity) (by positivity)
    have hThree : X^2*C*‖(P i).flip‖*max (Z₁*U₀) (Z₀*U₁) ≤ X^2*C*2*(M*L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hFlip (by positivity)) hMax (by positivity) (by positivity)
    exact (add_le_add (add_le_add hOne hTwo) hThree).trans_eq (by ring)
  have hS : (∑ i : Fin 3, B i) ≤ 3*((2+4*C)*X^2*M*L) :=
    (Finset.sum_le_sum fun i _ => hB i).trans_eq (by simp [Finset.sum_const,nsmul_eq_mul])
  have hRate : F ≤ X^3*M*L := by
    apply hFL.trans
    have hOne : 1 ≤ X^3*M := by
      have hThree : 1 ≤ X^3 := by
        simpa only [pow_zero] using pow_le_pow_right₀ hX₁ (Nat.zero_le 3)
      simpa only [one_mul] using mul_le_mul hThree hM₁ (by norm_num) (by positivity)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hL
  have hExp : X^4*M ≤ (2:ℝ)^(8*(n+1)^2) := by
    rw [show X^4*M = (2:ℝ)^(4*n+4*(n+1)^2) by
      simp only [X,M,pow_add,show 4*n = n*4 by omega,pow_mul]]
    apply pow_le_pow_right₀ (by norm_num)
    have hs : n+1 ≤ (n+1)^2 := by
      calc
        n+1 = (n+1)*1 := (Nat.mul_one _).symm
        _ ≤ (n+1)*(n+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := (pow_two (n+1)).symm
    omega
  have hEq : (2:ℝ)^(2*n) = X^2 := by rw [show 2*n = n*2 by omega,pow_mul]
  simp only [hEq]
  change X*(F+X*∑ i : Fin 3, B i) ≤ _
  calc
    _ ≤ X*(X^3*M*L+X*(3*((2+4*C)*X^2*M*L))) :=
      mul_le_mul_of_nonneg_left (add_le_add hRate (mul_le_mul_of_nonneg_left hS (by positivity))) (by positivity)
    _ = (7+12*C)*(X^4*M)*L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith only [hC] : 7+12*C ≤ 12*(C+1)) hExp (by positivity) (by positivity)) hL

end ChaplyginBlowup.Acoustic
