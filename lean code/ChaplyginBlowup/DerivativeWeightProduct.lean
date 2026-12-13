import ChaplyginBlowup.DerivativeWeight
import ChaplyginBlowup.OpenAIGeometry.ReciprocalBinomial
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The product part of the manuscript's derivative-weight calculus uses
the exact Leibniz coefficients and a sum bounded independently of order. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.DerivativeWeight

theorem sum_inv_choose_le_three (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), ((m.choose j : ℝ)⁻¹)) ≤ 3 := by
  simpa only [one_div] using EulerGevrey.sum_inv_choose_le_three m

theorem choose_mul_weights_le {m j : ℕ} (hj : j ≤ m)
    {A R S H : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hRH : R ≤ H) (hSH : S ≤ H) :
    (m.choose j:ℝ)*weight j A R*weight (m-j) A S ≤
        ((m.choose j:ℝ)⁻¹)*weight m A H := by
  have hH : 0 ≤ H := hR.trans hRH
  let c := (m.choose j:ℝ)
  have hc : 0 < c := by
    dsimp only [c]
    exact_mod_cast Nat.choose_pos hj
  have hfac : (m.factorial:ℝ) = c*(j.factorial:ℝ)*((m-j).factorial:ℝ) := by
    dsimp only [c]
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
  have hcomb : c*(j.factorial:ℝ)^2*((m-j).factorial:ℝ)^2 = c⁻¹*(m.factorial:ℝ)^2 := by
    rw [hfac]
    field_simp [hc.ne'] <;> ring
  have hd : (j:ℝ)+((m-j:ℕ):ℝ) = m := by
    exact_mod_cast Nat.add_sub_of_le hj
  have hPow := pow_add_pow_le (Nat.cast_nonneg j : (0:ℝ) ≤ j)
    (Nat.cast_nonneg (m-j) : (0:ℝ) ≤ ((m-j:ℕ):ℝ)) (by norm_num : 16 ≠ 0)
  rw [hd] at hPow
  have hRad : H^j*H^(m-j) = H^m := by rw [← pow_add, Nat.add_sub_of_le hj]
  change c*weight j A R*weight (m-j) A S ≤ c⁻¹*weight m A H
  calc
    _ ≤ c*weight j A H*weight (m-j) A H := by
      unfold weight
      gcongr <;> positivity
    _ = (H^j*H^(m-j))*(c*(j.factorial:ℝ)^2*((m-j).factorial:ℝ)^2)*
        Real.exp (A*((j:ℝ)^16+((m-j:ℕ):ℝ)^16)) := by
      simp only [weight,mul_add,Real.exp_add]
      ring
    _ ≤ c⁻¹*weight m A H := by
      rw [hRad,hcomb,weight]
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPow hA)
      calc
        _ ≤ H^m*(c⁻¹*(m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by ring

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 5100000 in
theorem norm_iteratedFDerivWithin_bilinear_le_weight
    (B : Y →L[ℝ] Z →L[ℝ] W) (hB : ‖B‖ ≤ 1)
    {f : X → Y} {g : X → Z} {s : Set X} {x : X} (hx : x ∈ s)
    (hs : UniqueDiffOn ℝ s) (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    {A R S C D : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hS : 0 ≤ S) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : ∀ n, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ C*weight n A R)
    (hG : ∀ n, ‖iteratedFDerivWithin ℝ n g s x‖ ≤ D*weight n A S)
    (m : ℕ) :
    ‖iteratedFDerivWithin ℝ m (fun y => B (f y) (g y)) s x‖ ≤
      3*C*D*weight m A (max R S) := by
  let H := max R S
  have hH : 0 ≤ H := hR.trans (le_max_left _ _)
  have hW : 0 ≤ weight m A H := by unfold weight; positivity
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one hf hg hs hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m) hB
  calc
    _ ≤ _ := h
    _ ≤ ∑ j ∈ Finset.range (m+1),
        (C*D*weight m A H)*((m.choose j:ℝ)⁻¹) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j ≤ m := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
      calc
        _ ≤ (m.choose j:ℝ)*(C*weight j A R)*(D*weight (m-j) A S) := by
          have hJ : 0 ≤ (m.choose j : ℝ) := Nat.cast_nonneg _
          have hWj : 0 ≤ weight j A R := by unfold weight; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hF j) hJ) (hG (m-j))
            (norm_nonneg _) (mul_nonneg hJ (mul_nonneg hC hWj))
        _ = C*D*((m.choose j:ℝ)*weight j A R*weight (m-j) A S) := by ring
        _ ≤ C*D*(((m.choose j:ℝ)⁻¹)*weight m A H) :=
          mul_le_mul_of_nonneg_left
            (choose_mul_weights_le hjm hA hR hS (le_max_left _ _) (le_max_right _ _)) (mul_nonneg hC hD)
        _ = _ := by ring
    _ = (C*D*weight m A H)*(∑ j ∈ Finset.range (m+1), (m.choose j:ℝ)⁻¹) := by
      rw [Finset.mul_sum]
    _ ≤ (C*D*weight m A H)*3 :=
      mul_le_mul_of_nonneg_left (sum_inv_choose_le_three m) (mul_nonneg (mul_nonneg hC hD) hW)
    _ = _ := by ring

end ChaplyginBlowup.DerivativeWeight
