import ChaplyginBlowup.OuterTimeWindows
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The actual time widths of Section 6.5.  The fast scale z is indexed
so that z 0 = x₀^(1/4) and z n = y_(n+1)^(1/2). -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup

def outerFastScale (z₀ : ℝ) : ℕ → ℝ
  | 0 => z₀
  | n+1 => outerFastScale z₀ n ^ 2

def outerSlowWidth (z₀ : ℝ) : ℕ → ℝ
  | 0 => ((z₀ ^ 4) ^ 498)⁻¹
  | n+1 => (outerFastScale z₀ n) ^ 12 * Real.exp (-(outerFastScale z₀ n) / 2)

def outerFrameScale (z₀ : ℝ) : ℕ → ℝ
  | 0 => z₀ ^ 4
  | n+1 => outerFastScale z₀ n ^ 4

def outerShearSize (z₀ : ℝ) : ℕ → ℝ
  | 0 => (z₀ ^ 4) ^ 1000
  | n+1 => Real.exp (outerFastScale z₀ n)

private theorem outerFastScale_ge {z₀ : ℝ} (hz₀ : 1 ≤ z₀) (n : ℕ) :
    z₀ ≤ outerFastScale z₀ n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [outerFastScale]
    have hn' := hz₀.trans hn
    exact hn.trans (by nlinarith only [mul_le_mul_of_nonneg_left hn' (zero_le_one.trans hn')])

theorem outerSlowWidth_pos {z₀ : ℝ} (hz₀ : 1 ≤ z₀) (n : ℕ) :
    0 < outerSlowWidth z₀ n := by
  have h₀ : 0 < z₀ := zero_lt_one.trans_le hz₀
  cases n with
  | zero =>
    exact inv_pos.mpr (pow_pos (pow_pos h₀ _) _)
  | succ n =>
    exact mul_pos (pow_pos (h₀.trans_le (outerFastScale_ge hz₀ n)) _) (Real.exp_pos _)

theorem outerSlowWidth_eq {z₀ : ℝ} (hz₀ : 1 ≤ z₀) (n : ℕ) :
    outerSlowWidth z₀ n =
      outerFrameScale z₀ (n+1) * outerFrameScale z₀ n / Real.sqrt (outerShearSize z₀ n) := by
  cases n with
  | zero =>
    let x := z₀ ^ 4
    have hx : 0 < x := pow_pos (zero_lt_one.trans_le hz₀) 4
    change (x^498)⁻¹ = x*x/Real.sqrt (x^1000)
    rw [show x^1000 = (x^500)^2 from pow_mul x 500 2,
      Real.sqrt_sq (pow_nonneg hx.le 500)]
    apply (eq_div_iff (pow_pos hx 500).ne').2
    rw [show x^500 = x^498 * x^2 from pow_add x 498 2,
      ← mul_assoc,inv_mul_cancel₀ (pow_pos hx 498).ne',one_mul,pow_two]
  | succ n =>
    let z := outerFastScale z₀ n
    change z^12*Real.exp (-z/2) = ((z^2)^4*z^4) / Real.sqrt (Real.exp z)
    have hE : Real.sqrt (Real.exp z) = Real.exp (z/2) := by
      apply (Real.sqrt_eq_iff_eq_sq (Real.exp_pos z).le (Real.exp_pos _).le).2
      rw [pow_two,← Real.exp_add,add_halves]
    rw [hE,show -z/2 = -(z/2) by ring,Real.exp_neg,div_eq_mul_inv]
    congr 1
    rw [← pow_mul,← pow_add]

theorem outer_target_delay_bounds {a β X Y A : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hA : 0 < A)
    (ha : a ∈ Set.Icc (1/2) 2) (hβ : β*X^2 ∈ Set.Icc (1/2) 2) :
    let d := Y*X/Real.sqrt A
    d/2 ≤ Y/Real.sqrt (β*a*A) ∧ Y/Real.sqrt (β*a*A) ≤ 2*d := by
  intro d
  let b := β*X^2
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 1/2).trans_le ha.1
  have hb₀ : 0 < b := (by norm_num : (0:ℝ) < 1/2).trans_le hβ.1
  have hβ₀ : 0 < β := pos_of_mul_pos_left hb₀ (sq_nonneg X)
  have hq₀ : 0 < β*a*A := mul_pos (mul_pos hβ₀ ha₀) hA
  have hab₀ : 0 < a*b := mul_pos ha₀ hb₀
  have hB : (1/2:ℝ)^2 ≤ a*b := by
    rw [pow_two]
    exact mul_le_mul ha.1 hβ.1 (by norm_num) ha₀.le
  have hC : a*b ≤ (2:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul ha.2 hβ.2 hb₀.le (by norm_num)
  have hB' : 1/2 ≤ Real.sqrt (a*b) := (Real.le_sqrt (by norm_num) hab₀.le).2 hB
  have hC' : Real.sqrt (a*b) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num,hC⟩
  have hQ : Real.sqrt (β*a*A)*X = Real.sqrt (a*b)*Real.sqrt A := calc
    _ = Real.sqrt ((β*a*A)*X^2) := by rw [Real.sqrt_mul hq₀.le,Real.sqrt_sq hX.le]
    _ = Real.sqrt ((a*b)*A) := by congr 1; dsimp only [b]; ring
    _ = _ := Real.sqrt_mul hab₀.le A
  have hQa : 0 < Real.sqrt (β*a*A) := Real.sqrt_pos.2 hq₀
  have hSa : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hSb : 0 < Real.sqrt (a*b) := Real.sqrt_pos.2 hab₀
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hY.le hX.le) hSa.le
  have hEq : Y/Real.sqrt (β*a*A) = d/Real.sqrt (a*b) := by
    apply (eq_div_iff hSb.ne').2
    apply (eq_div_iff hSa.ne').2
    rw [show (Y/Real.sqrt (β*a*A))*Real.sqrt (a*b)*Real.sqrt A =
      (Y/Real.sqrt (β*a*A))*(Real.sqrt (a*b)*Real.sqrt A) by ring,← hQ]
    rw [← mul_assoc,div_mul_cancel₀ _ hQa.ne']
  rw [hEq]
  refine ⟨div_le_div_of_nonneg_left hd hSb hC',?_⟩
  calc
    _ ≤ d/(1/2) := div_le_div_of_nonneg_left hd (by norm_num) hB'
    _ = _ := by ring

private theorem outer_width_eventually_small (p : ℕ) :
    ∃ S : ℝ, ∀ z ≥ S, z ^ p * Real.exp (-z/2) < 1/2 := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))
  have h' := h.const_mul ((2:ℝ) ^ p)
  have hT : Tendsto (fun z : ℝ => z ^ p * Real.exp (-z/2)) atTop (𝓝 0) := by
    rw [mul_zero] at h'
    refine h'.congr fun z => ?_
    change (2:ℝ)^p * (((1/2:ℝ)*z)^p * Real.exp (-((1/2:ℝ)*z))) = _
    rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2*z) = z by ring,
      show -((1/2:ℝ)*z) = -z/2 by ring]
  exact eventually_atTop.1 (hT.eventually_lt_const (by norm_num))

/-- For all sufficiently large seed scales, all actual slow-time widths
decrease by at least a factor of two, including the first transition. -/
theorem exists_outerSlowWidth_dyadic_threshold :
    ∃ S : ℝ, 2 ≤ S ∧ ∀ z₀ ≥ S, ∀ n,
      outerSlowWidth z₀ (n+1) ≤ outerSlowWidth z₀ n / 2 := by
  obtain ⟨S₀,h₀⟩ := outer_width_eventually_small 2004
  obtain ⟨S₁,h₁⟩ := outer_width_eventually_small 12
  let S := max 2 (max S₀ S₁)
  have h₂ : 2 ≤ S := le_max_left _ _
  have hS₀ : S₀ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS₁ : S₁ ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨S,h₂,fun z₀ hz n => ?_⟩
  have hz₂ : 2 ≤ z₀ := h₂.trans hz
  have hz₁ : 1 ≤ z₀ := (by norm_num : (1:ℝ) ≤ 2).trans hz₂
  have hzpos : 0 < z₀ := zero_lt_one.trans_le hz₁
  cases n with
  | zero =>
    change z₀^12 * Real.exp (-z₀/2) ≤ ((z₀^4)^498)⁻¹ / 2
    have hPow : (z₀^4)^498 = z₀^1992 := (pow_mul z₀ 4 498).symm
    rw [hPow, inv_eq_one_div, div_right_comm]
    apply (le_div_iff₀ (pow_pos hzpos _)).2
    have hEq : z₀^12 * Real.exp (-z₀/2) * z₀^1992 =
        z₀^2004 * Real.exp (-z₀/2) := by
      rw [mul_right_comm,← pow_add]
    rw [hEq]
    exact (h₀ z₀ (hS₀.trans hz)).le
  | succ n =>
    let z := outerFastScale z₀ n
    have hR : 2 ≤ z := hz₂.trans (outerFastScale_ge hz₁ n)
    have hLp : z^12 * Real.exp (-z/2) ≤ 1/2 :=
      (h₁ z ((hS₁.trans hz).trans (outerFastScale_ge hz₁ n))).le
    have hE : Real.exp (-(z*z-z)/2) ≤ Real.exp (-z/2) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ z)]
    change (z^2)^12 * Real.exp (-(z^2)/2) ≤ (z^12 * Real.exp (-z/2))/2
    have hFactor : (z^2)^12 * Real.exp (-(z^2)/2) =
        (z^12 * Real.exp (-z/2)) * (z^12 * Real.exp (-(z*z-z)/2)) := by
      rw [mul_mul_mul_comm,← Real.exp_add,
        show -z/2 + -(z*z-z)/2 = -(z^2)/2 by ring, ← pow_add, ← pow_mul]
    have hZ : 0 ≤ z^12 := by positivity
    rw [hFactor]
    calc
      _ ≤ (z^12 * Real.exp (-z/2)) * (1/2) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hE hZ).trans hLp) (mul_nonneg hZ (Real.exp_pos _).le)
      _ = _ := by ring

end ChaplyginBlowup
