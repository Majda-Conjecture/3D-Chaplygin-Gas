import ChaplyginBlowup.SobolevTaylorLowPass
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-! Consecutive smooth low-passes leave a multiplier supported in a
dyadic annulus. Every frequency lies in at most two such annuli. -/

noncomputable section

open Finset
open scoped FourierTransform SchwartzMap

namespace ChaplyginBlowup.Sobolev

def taylorDeltaSymbol (j : ℕ) (ξ : Space) : ℂ :=
  taylorCutoff (((2:ℝ)^(j+1))⁻¹ • ξ)-taylorCutoff (((2:ℝ)^j)⁻¹ • ξ)

def taylorDelta (j : ℕ) (f : 𝓢(Space,ℂ)) : 𝓢(Space,ℂ) :=
  taylorLowPass (j+1) f-taylorLowPass j f

theorem fourier_taylorDelta (j : ℕ) (f : 𝓢(Space,ℂ)) (ξ : Space) :
    (𝓕 (taylorDelta j f)) ξ = taylorDeltaSymbol j ξ*(𝓕 f) ξ := by
  have h : 𝓕 (taylorLowPass (j+1) f-taylorLowPass j f) =
      𝓕 (taylorLowPass (j+1) f)-𝓕 (taylorLowPass j f) :=
    (FourierTransform.fourierCLM ℂ (𝓢(Space,ℂ))).map_sub _ _
  rw [taylorDelta,h]
  change (𝓕 (taylorLowPass (j+1) f)) ξ-(𝓕 (taylorLowPass j f)) ξ = _
  rw [fourier_taylorLowPass,fourier_taylorLowPass,taylorDeltaSymbol,sub_mul]

private theorem norm_inv_smul_scale {r : ℝ} (hr : 0 < r) (ξ : Space) :
    ‖r⁻¹ • ξ‖ = ‖ξ‖/r := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),div_eq_mul_inv,mul_comm]

theorem taylorDeltaSymbol_annulus {j : ℕ} {ξ : Space} (h : taylorDeltaSymbol j ξ ≠ 0) :
    (2:ℝ)^j < ‖ξ‖ ∧ ‖ξ‖ < (2:ℝ)^(j+2) := by
  have scale (k : ℕ) : 0 < (2:ℝ)^k := by positivity
  have inc (i k : ℕ) (hik : i ≤ k) : (2:ℝ)^i ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hik
  constructor
  · by_contra! hLow
    have hOne (k : ℕ) (hk : j ≤ k) : ‖((2:ℝ)^k)⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_inv_smul_scale (scale k),div_le_one (scale k)]
      exact hLow.trans (inc _ _ hk)
    exact h (by rw [taylorDeltaSymbol,taylorCutoff_one (hOne _ (Nat.le_succ _)),
      taylorCutoff_one (hOne _ le_rfl),sub_self])
  · by_contra! hHigh
    have hZero (k : ℕ) (hk : k ≤ j+1) : 2 ≤ ‖((2:ℝ)^k)⁻¹ • ξ‖ := by
      rw [norm_inv_smul_scale (scale k),le_div_iff₀ (scale k),mul_comm 2,← pow_succ]
      exact (inc _ _ (Nat.succ_le_succ hk)).trans hHigh
    exact h (by rw [taylorDeltaSymbol,taylorCutoff_zero (hZero _ le_rfl),
      taylorCutoff_zero (hZero _ (Nat.le_succ _)),sub_self])

theorem card_taylorDeltaSymbol_ne_zero_le_two (J : Finset ℕ) (ξ : Space) :
    (J.filter fun j => taylorDeltaSymbol j ξ ≠ 0).card ≤ 2 := by
  classical
  let I := J.filter fun j => taylorDeltaSymbol j ξ ≠ 0
  change I.card ≤ 2
  by_cases hI : I.Nonempty
  · let a := I.min' hI
    have ha : a ∈ I := I.min'_mem hI
    have hBounds := taylorDeltaSymbol_annulus (mem_filter.mp ha).2
    have hSubset : I ⊆ Icc a (a+1) := by
      intro j hj
      have hjLow := I.min'_le j hj
      have hjHigh : j ≤ a+1 := by
        by_contra! hf
        have hPower : (2:ℝ)^(a+2) ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) (by omega)
        have hBelow := (taylorDeltaSymbol_annulus (mem_filter.mp hj).2).1
        exact (not_lt_of_ge (hPower.trans hBelow.le)) hBounds.2
      exact mem_Icc.mpr ⟨hjLow,hjHigh⟩
    exact (card_le_card hSubset).trans_eq (by rw [Nat.card_Icc]; omega)
  · rw [not_nonempty_iff_eq_empty.mp hI]
    simp

theorem sum_taylorDeltaSymbol_weight_sq_le {s : ℝ} (hs : 0 ≤ s) (J : Finset ℕ) (ξ : Space) :
    (∑ j ∈ J, (((2:ℝ)^j)^s*‖taylorDeltaSymbol j ξ‖)^2) ≤ 2*(‖ξ‖^s)^2 := by
  classical
  let I := J.filter fun j => taylorDeltaSymbol j ξ ≠ 0
  let f (j : ℕ) := (((2:ℝ)^j)^s*‖taylorDeltaSymbol j ξ‖)^2
  have hFilt : (∑ j ∈ I, f j) = ∑ j ∈ J, f j := by
    dsimp only [I]
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases h : taylorDeltaSymbol j ξ = 0 <;> simp [h,f]
  have hCard : (I.card:ℝ) ≤ 2 := by exact_mod_cast card_taylorDeltaSymbol_ne_zero_le_two J ξ
  rw [← hFilt]
  calc
    _ ≤ ∑ j ∈ I, (‖ξ‖^s)^2 := by
      apply sum_le_sum
      intro j hj
      have hj' := (taylorDeltaSymbol_annulus (mem_filter.mp hj).2).1
      have nonneg : 0 ≤ ((2:ℝ)^j)^s*‖taylorDeltaSymbol j ξ‖ := by positivity
      exact pow_le_pow_left₀ nonneg (by
        apply (mul_le_mul_of_nonneg_left (norm_taylorCutoff_sub_le_one _ _) (by positivity)).trans
        rw [mul_one]
        exact Real.rpow_le_rpow (by positivity) hj'.le hs) 2
    _ = (I.card:ℝ)*(‖ξ‖^s)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)

end ChaplyginBlowup.Sobolev
