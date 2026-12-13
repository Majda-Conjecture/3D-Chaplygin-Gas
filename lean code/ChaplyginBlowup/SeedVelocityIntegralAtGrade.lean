import ChaplyginBlowup.DerivativeWeight
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The time integral in the spatial displacement estimate uses the
highest velocity grade only once. The integrated scalar is explicitly
integrable on the closed interval. -/
noncomputable section
open Set MeasureTheory Finset
namespace ChaplyginBlowup.Seed
open DerivativeWeight

theorem velocity_word_sum_integral_at_grade {T H K A : ℝ} (r : ℕ)
    (t₀ : 0 ≤ T) (h₀ : 0 ≤ H) (hk : 1 ≤ K) (ha : 0 ≤ A)
    (F : ℕ → ℝ → ℝ)
    (memb : ∀ i ≤ r, IntegrableOn (F i) (Icc 0 T))
    (bounds : ∀ i ≤ r, ∀ t ∈ Icc 0 T, F i t ≤ H * weight i A K) :
    let D (t : ℝ) := ∑ j : Fin r, F (j.val+1) t
    IntegrableOn D (Icc 0 T) ∧ (∫ u in Icc 0 T, D u) ≤ T*((r:ℝ)*(H*weight r A K)) := by
  intro D
  have rising {i : ℕ} (hi : i ≤ r) : weight i A K ≤ weight r A K := by
    have f : (i.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hi
    unfold weight
    exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hk hi)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) f 2) (sq_nonneg _) (pow_nonneg (zero_le_one.trans hk) _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg i) (Nat.cast_le.mpr hi) 16) ha))
      (Real.exp_pos _).le (by positivity)
  have hD : IntegrableOn D (Icc 0 T) := integrable_finsetSum (univ : Finset (Fin r))
    (fun j _ => memb _ (Nat.succ_le_of_lt j.isLt))
  refine ⟨hD,?_⟩
  let C := (r:ℝ)*(H*weight r A K)
  have cap (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≤ C := calc
    _ ≤ ∑ _j : Fin r, H * weight r A K := sum_le_sum (fun j _ => (bounds _ (Nat.succ_le_of_lt j.isLt) t ht).trans
      (mul_le_mul_of_nonneg_left (rising (Nat.succ_le_of_lt j.isLt)) h₀))
    _ = _ := by simp [C]
  have fin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  calc
    _ ≤ ∫ _u in Icc (0:ℝ) T, C := setIntegral_mono_on hD (integrable_const C) measurableSet_Icc cap
    _ = _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le t₀,sub_zero,smul_eq_mul]

end ChaplyginBlowup.Seed
