import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Numerical sums in the four same-order acoustic source budgets. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

private theorem orderBudget_mul {H a b U V : ℝ} (hH : 0 ≤ H) (hU : 0 ≤ U) {p q : ℕ}
    (ha : |a| ≤ H^p*U) (hb : |b| ≤ H^q*V) : |a*b| ≤ H^(p+q)*(U*V) := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (mul_nonneg (pow_nonneg hH _) hU)).trans_eq
    (by rw [pow_add]; ring)

private theorem orderBudget_add {H a b U : ℝ} (hH : 2 ≤ H) (hU : 0 ≤ U) {p q : ℕ}
    (ha : |a| ≤ H^p*U) (hb : |b| ≤ H^q*U) : |a+b| ≤ H^(max p q+1)*U := by
  have hH₁ : 1 ≤ H := one_le_two.trans hH
  let r := max p q
  have hA := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ (le_max_left p q)) hU
  have hB := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH₁ (le_max_right p q)) hU
  calc
    _ ≤ |a|+|b| := abs_add_le _ _
    _ ≤ H^r*U+H^r*U := add_le_add (ha.trans hA) (hb.trans hB)
    _ = (2*H^r)*U := by ring
    _ ≤ _ := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hH (pow_nonneg (zero_le_one.trans hH₁) _)) hU

private theorem orderBudget_mono {H x U V : ℝ} {p q : ℕ} (hH : 1 ≤ H) (hU : 0 ≤ U)
    (hp : p ≤ q) (hUV : U ≤ V) (hx : |x| ≤ H^p*U) : |x| ≤ H^q*V :=
  hx.trans (mul_le_mul (pow_le_pow_right₀ hH hp) hUV hU (pow_nonneg (zero_le_one.trans hH) _))

/-- The same bound on the low/high structure in the two flux terms. -/
theorem acousticFluxCost_abs_le_of_stepBounds
    {H B S D c Ahi Alo Wlo Whi : ℝ} (hH : 2 ≤ H) (hB : 0 ≤ B) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hBS : B*S ≤ D) (hc : |c| ≤ H^2) (hAhi : |Ahi| ≤ H*B) (hAlo : |Alo| ≤ H^2)
    (hWlo : |Wlo| ≤ H^3*S) (hWhi : |Whi| ≤ H^3*D) :
    |c*(Ahi*Wlo+Alo*Whi)| ≤ H^8*D := by
  have hH₁ : 1 ≤ H := one_le_two.trans hH
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have hi : |Ahi*Wlo| ≤ H^4*D := orderBudget_mono hH₁ (mul_nonneg hB hS)
    (le_refl (1+3)) hBS (orderBudget_mul (p := 1) hH₀ hB (by simpa only [pow_one] using hAhi) hWlo)
  have lo : |Alo*Whi| ≤ H^5*D := by
    simpa only [one_mul] using orderBudget_mul (p := 2) (U := 1) hH₀ zero_le_one (by simpa only [mul_one] using hAlo) hWhi
  have hSum : |Ahi*Wlo+Alo*Whi| ≤ H^6*D := orderBudget_add hH hD hi lo
  simpa only [one_mul] using orderBudget_mul (p := 2) (U := 1) hH₀ zero_le_one
    (by simpa only [mul_one] using hc) hSum

/-- The two exact products in the scalar external source. High background
regularity is accompanied by the fixed low inhomogeneous source. -/
theorem acousticScalarExternalCost_abs_le_of_stepBounds
    {H B S D c Ahi Alo Nlo Nhi Flo Fhi : ℝ} (hH : 2 ≤ H) (hB : 0 ≤ B) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hBS : B*S ≤ D) (hc : |c| ≤ H^2) (hAhi : |Ahi| ≤ H*B) (hAlo : |Alo| ≤ H^2)
    (hNlo : |Nlo| ≤ H) (hNhi : |Nhi| ≤ H) (hFlo : |Flo| ≤ H^10*S) (hFhi : |Fhi| ≤ H^10*D) :
    |Fhi+c*(Ahi*(Nlo*Flo)+Alo*(Nhi*Fhi))| ≤ H^17*D := by
  have hH₁ : 1 ≤ H := one_le_two.trans hH
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have hf : |Nlo*Flo| ≤ H^11*S := by
    simpa only [one_mul,pow_one,mul_one] using orderBudget_mul hH₀ zero_le_one (p := 1) (U := 1)
      (by simpa only [pow_one,mul_one] using hNlo) hFlo
  have hf' : |Nhi*Fhi| ≤ H^11*D := by
    simpa only [one_mul,pow_one,mul_one] using orderBudget_mul hH₀ zero_le_one (p := 1) (U := 1)
      (by simpa only [pow_one,mul_one] using hNhi) hFhi
  have hi : |Ahi*(Nlo*Flo)| ≤ H^12*D := orderBudget_mono hH₁ (mul_nonneg hB hS)
    (le_refl (1+11)) hBS (orderBudget_mul (p := 1) hH₀ hB (by simpa only [pow_one] using hAhi) hf)
  have lo : |Alo*(Nhi*Fhi)| ≤ H^13*D := by
    simpa only [one_mul] using orderBudget_mul hH₀ zero_le_one (p := 2) (U := 1)
      (by simpa only [mul_one] using hAlo) hf'
  have hSum : |Ahi*(Nlo*Flo)+Alo*(Nhi*Fhi)| ≤ H^14*D := orderBudget_add hH hD hi lo
  have hProduct : |c*(Ahi*(Nlo*Flo)+Alo*(Nhi*Fhi))| ≤ H^16*D := by
    simpa only [one_mul] using orderBudget_mul hH₀ zero_le_one (p := 2) (U := 1)
      (by simpa only [mul_one] using hc) hSum
  exact orderBudget_add hH hD hFhi hProduct

/-- Each of the actual scalar, pressure, and velocity feedback remainders
has a high coefficient on the fixed low term and fixed coefficients on
its predecessor term. -/
theorem acousticFeedbackCost_abs_le_of_stepBounds
    {H B S D c C Ahi Alo L Ulo Uhi : ℝ} (hH : 2 ≤ H) (hB : 0 ≤ B) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hBS : B*S ≤ D) (hc : |c| ≤ H) (hC : |C| ≤ H)
    (hAhi : |Ahi| ≤ H*B) (hAlo : |Alo| ≤ H^2) (hL : |L| ≤ H^3)
    (hUlo : |Ulo| ≤ H^3*S) (hUhi : |Uhi| ≤ H^3*D) :
    |c*C*Ahi*Ulo+c*(C*Alo+L)*Uhi| ≤ H^9*D := by
  have hH₁ : 1 ≤ H := one_le_two.trans hH
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have hcc : |c*C| ≤ H^2*1 := by
    simpa only [one_mul] using orderBudget_mul (p := 1) (q := 1) (U := 1) (V := 1) hH₀ zero_le_one
      (by simpa only [pow_one,mul_one] using hc) (by simpa only [pow_one,mul_one] using hC)
  have hHiA : |c*C*Ahi| ≤ H^3*B := by
    simpa only [one_mul] using orderBudget_mul (q := 1) (V := B) hH₀ zero_le_one hcc
      (by simpa only [pow_one] using hAhi)
  have hi : |c*C*Ahi*Ulo| ≤ H^6*D := orderBudget_mono hH₁ (mul_nonneg hB hS)
    (le_refl (3+3)) hBS (orderBudget_mul hH₀ hB hHiA hUlo)
  have hCA : |C*Alo| ≤ H^3*1 := by
    simpa only [one_mul] using orderBudget_mul (p := 1) (q := 2) (U := 1) (V := 1) hH₀ zero_le_one
      (by simpa only [pow_one,mul_one] using hC) (by simpa only [mul_one] using hAlo)
  have hLowA : |C*Alo+L| ≤ H^4*1 := orderBudget_add hH zero_le_one hCA (by simpa only [mul_one] using hL)
  have hLowC : |c*(C*Alo+L)| ≤ H^5*1 := by
    simpa only [one_mul] using orderBudget_mul hH₀ zero_le_one
      (p := 1) (U := 1) (by simpa only [pow_one,mul_one] using hc) hLowA
  have lo : |c*(C*Alo+L)*Uhi| ≤ H^8*D := by
    simpa only [one_mul] using orderBudget_mul hH₀ zero_le_one hLowC hUhi
  exact orderBudget_add hH hD hi lo

/-- The scalar external term uses the original mass forcing and the
recovered velocity, both evaluated at the same order. -/
theorem acousticInhomogeneousCost_abs_le_of_stepBounds
    {H D t c F W U : ℝ} (hH : 2 ≤ H) (hD : 0 ≤ D)
    (ht : |t| ≤ H) (hc : |c| ≤ H) (hF : |F| ≤ D) (hW : |W| ≤ H^7)
    (hU : |U| ≤ H*D) : |c*F+W*(t*U)| ≤ H^10*D := by
  have hH₀ : 0 ≤ H := zero_le_two.trans hH
  have hFirst : |c*F| ≤ H^1*D := by
    simpa only [one_mul,pow_one,mul_one,pow_zero,Nat.add_zero] using
      orderBudget_mul (p := 1) (q := 0) (U := 1) hH₀ zero_le_one
        (by simpa only [pow_one,mul_one] using hc) (by simpa only [pow_zero,one_mul] using hF)
  have hTime : |t*U| ≤ H^2*D := by
    simpa only [one_mul] using orderBudget_mul (p := 1) (q := 1) (U := 1) hH₀ zero_le_one
      (by simpa only [pow_one,mul_one] using ht) (by simpa only [pow_one] using hU)
  have hSecond : |W*(t*U)| ≤ H^9*D := by
    simpa only [one_mul] using orderBudget_mul (p := 7) (U := 1) hH₀ zero_le_one
      (by simpa only [mul_one] using hW) hTime
  exact orderBudget_add hH hD hFirst hSecond

/-- The pressure budget contains the original vector force, its leading
velocity contribution, the density remainder, and both feedback exchanges. -/
theorem acousticPressureCost_abs_le_of_stepBounds
    {H D t c F V R S U : ℝ} (hH : 2 ≤ H) (hD : 0 ≤ D)
    (ht : |t| ≤ H) (hc : |c| ≤ H) (hF : |F| ≤ D) (hV : |V| ≤ H^5*D)
    (hR : |R| ≤ H*D) (hS : |S| ≤ H^9*D) (hU : |U| ≤ H^9*D) :
    |t*(c*F+V+R+S+U)| ≤ H^12*D := by
  have hH₀ : 0 ≤ H := zero_le_two.trans hH
  have hFirst : |c*F| ≤ H^1*D := by
    simpa only [one_mul,pow_one,mul_one,pow_zero,Nat.add_zero] using
      orderBudget_mul (p := 1) (q := 0) (U := 1) hH₀ zero_le_one
        (by simpa only [pow_one,mul_one] using hc) (by simpa only [pow_zero,one_mul] using hF)
  have h1 : |c*F+V| ≤ H^6*D := orderBudget_add hH hD hFirst hV
  have h2 : |c*F+V+R| ≤ H^7*D := orderBudget_add (q := 1) hH hD h1 (by simpa only [pow_one] using hR)
  have h3 : |c*F+V+R+S| ≤ H^10*D := orderBudget_add hH hD h2 hS
  have h4 : |c*F+V+R+S+U| ≤ H^11*D := orderBudget_add hH hD h3 hU
  simpa only [one_mul] using orderBudget_mul (p := 1) (U := 1) hH₀ zero_le_one
    (by simpa only [pow_one,mul_one] using ht) h4

end ChaplyginBlowup.Acoustic
