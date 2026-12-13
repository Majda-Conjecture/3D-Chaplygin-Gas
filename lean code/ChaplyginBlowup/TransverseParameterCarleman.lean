import ChaplyginBlowup.DerivativeWeight
import Mathlib.Analysis.SpecificLimits.Basic

/-! The same derivative weights close the history-and-forward estimate
for the normalized transverse parameter equation. -/

noncomputable section

open Finset ChaplyginBlowup.DerivativeWeight
namespace ChaplyginBlowup.Ray

private theorem transverseParameter_weight_mul_le {A r R : ℝ}
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hR : 0 < R) {m j : ℕ} (hj : j ≤ m) :
    (m.choose j:ℝ)*weight j A r*weight (m-j) A R ≤ (r/R)^j*weight m A R := by
  have hC : 1 ≤ (m.choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hF : (m.choose j:ℝ)*(j.factorial:ℝ)*((m-j).factorial:ℝ) = (m.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hf : (m.choose j:ℝ)*(j.factorial:ℝ)^2*((m-j).factorial:ℝ)^2 ≤ (m.factorial:ℝ)^2 := by
    calc
      _ ≤ (m.choose j:ℝ)^2*(j.factorial:ℝ)^2*((m-j).factorial:ℝ)^2 := by
        gcongr
        exact le_self_pow₀ hC (by decide)
      _ = _ := by rw [← mul_pow,← mul_pow,hF]
  have hS : (j:ℝ)+((m-j:ℕ):ℝ) = (m:ℝ) := by
    exact_mod_cast Nat.add_sub_of_le hj
  have hE : (j:ℝ)^16+((m-j:ℕ):ℝ)^16 ≤ (m:ℝ)^16 := by
    rw [← hS]
    exact pow_add_pow_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by decide)
  have hExp : Real.exp (A*(j:ℝ)^16)*Real.exp (A*((m-j:ℕ):ℝ)^16) ≤ Real.exp (A*(m:ℝ)^16) := by
    rw [← Real.exp_add,← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE hA)
  have hPow : r^j*R^(m-j) = (r/R)^j*R^m := by
    rw [div_pow,show R^m = R^j*R^(m-j) by rw [← pow_add,Nat.add_sub_of_le hj]]
    field_simp
  calc
    _ = (r^j*R^(m-j))*((m.choose j:ℝ)*(j.factorial:ℝ)^2*((m-j).factorial:ℝ)^2)*
        (Real.exp (A*(j:ℝ)^16)*Real.exp (A*((m-j:ℕ):ℝ)^16)) := by unfold weight; ring
    _ ≤ (r^j*R^(m-j))*(m.factorial:ℝ)^2*Real.exp (A*(m:ℝ)^16) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by positivity)) hExp (by positivity) (by positivity)
    _ = _ := by rw [hPow]; unfold weight; ring

private theorem transverseParameter_radius_sum_le (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (m : ℕ) :
    let r := (2*(1+K*B))⁻¹
    (K*B)*(∑ j ∈ range m, r^(j+1)) ≤ 1/2 := by
  intro r
  have hKB : 0 ≤ K*B := mul_nonneg hK hB
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hr₁ : r < 1 := by
    dsimp only [r]
    exact inv_lt_one_of_one_lt₀ (by linarith only [hKB])
  have hSum := (summable_geometric_of_lt_one hr₀ hr₁).mul_left r
  have hSum' : Summable (fun j : ℕ => r^(j+1)) := by
    simpa only [pow_succ',mul_comm] using hSum
  have hUpper := hSum'.sum_le_tsum (range m) (fun j _ => pow_nonneg hr₀ _)
  have hValue : (∑' j : ℕ, r^(j+1)) = r/(1-r) := by
    simp only [pow_succ',tsum_mul_left,tsum_geometric_of_lt_one hr₀ hr₁,div_eq_mul_inv]
  rw [hValue] at hUpper
  refine (mul_le_mul_of_nonneg_left hUpper hKB).trans ?_
  have hden : 0 < 2*(1+K*B) := by linarith only [hKB]
  have hden' : 0 < 1+2*(K*B) := by linarith only [hKB]
  have hEq : r/(1-r) = (1+2*(K*B))⁻¹ := by
    apply (div_eq_iff (sub_ne_zero.mpr hr₁.ne')).mpr
    rw [mul_comm ((1+2*(K*B))⁻¹),← div_eq_mul_inv]
    apply (eq_div_iff hden'.ne').mpr
    have hMul : r*(2*(1+K*B)) = 1 := inv_mul_cancel₀ hden.ne'
    nlinarith only [hMul]
  rw [hEq,← div_eq_mul_inv]
  exact (div_le_iff₀ hden').mpr (by linarith only [hKB])

set_option maxHeartbeats 10000000 in
/-- Quantitative induction for the differentiated normalized transverse
equation with the original binomial source and no loss of exponential
weight (e^{A m^{16}}). -/
theorem transverseParameterCarleman_of_leibniz {K B H₀ A r : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hH : 0 ≤ H₀) (hA : 0 ≤ A) (hr : 0 < r)
    (u : ℕ → ℝ)
    (hRec : ∀ m, u m ≤ K*(H₀*weight m A r+
      B*(∑ j ∈ range m, (m.choose (j+1):ℝ)*weight (j+1) A r*u (m-(j+1))))) :
    ∀ m, u m ≤ 2*K*H₀*weight m A (2*r*(1+K*B)) := by
  let R := 2*r*(1+K*B)
  let q := (2*(1+K*B))⁻¹
  have hKB : 0 ≤ K*B := mul_nonneg hK hB
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRr : r ≤ R := by
    have h₁ : 1 ≤ 2*(1+K*B) := by linarith only [hKB]
    calc
      r ≤ r*(2*(1+K*B)) := le_mul_of_one_le_right hr.le h₁
      _ = R := by dsimp only [R]; ring
  have hRatio : r/R = q := by
    dsimp only [R,q]
    field_simp
  have hNorm : 0 ≤ 2*K*H₀ := by positivity
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hData : weight m A r ≤ weight m A R := by
      unfold weight
      gcongr
    have hSum : (∑ j ∈ range m, (m.choose (j+1):ℝ)*weight (j+1) A r*u (m-(j+1))) ≤
        (2*K*H₀)*weight m A R*(∑ j ∈ range m,q^(j+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j+1 ≤ m := Nat.succ_le_of_lt (mem_range.mp hj)
      have hlt : m-(j+1) < m := by omega
      calc
        _ ≤ (m.choose (j+1):ℝ)*weight (j+1) A r*(2*K*H₀*weight (m-(j+1)) A R) :=
          mul_le_mul_of_nonneg_left (ih (m-(j+1)) hlt) (by unfold weight; positivity)
        _ = (2*K*H₀)*((m.choose (j+1):ℝ)*weight (j+1) A r*weight (m-(j+1)) A R) := by ring
        _ ≤ (2*K*H₀)*((r/R)^(j+1)*weight m A R) :=
          mul_le_mul_of_nonneg_left (transverseParameter_weight_mul_le hA hr.le hR hjm) hNorm
        _ = _ := by rw [hRatio]; ring
    have hSmall := transverseParameter_radius_sum_le K B hK hB m
    change (K*B)*(∑ j ∈ range m,q^(j+1)) ≤ 1/2 at hSmall
    calc
      _ ≤ K*(H₀*weight m A R+B*((2*K*H₀)*weight m A R*(∑ j ∈ range m,q^(j+1)))) :=
        (hRec m).trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hData hH) (mul_le_mul_of_nonneg_left hSum hB)) hK)
      _ = K*H₀*weight m A R+
          (2*K*H₀*weight m A R)*((K*B)*(∑ j ∈ range m,q^(j+1))) := by ring
      _ ≤ K*H₀*weight m A R+(2*K*H₀*weight m A R)*(1/2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hSmall (by unfold weight; positivity))
      _ = _ := by ring

end ChaplyginBlowup.Ray
