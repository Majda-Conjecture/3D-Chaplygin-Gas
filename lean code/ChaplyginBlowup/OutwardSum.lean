import ChaplyginBlowup.FieldSourceLimits
import Mathlib.Analysis.SpecificLimits.Basic

/-! In the radial Hardy estimate, let the tail over the outer annuli tend to zero on each time slice before taking the time norm. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Dyadic

/-- Iterating from an inner annulus to larger radii leaves a vanishing tail
whenever the spatial sizes are bounded at that time. -/
theorem outward_iteration {q : ℝ≥0∞} (hq : q < 1) (U D : ℤ → ℝ≥0∞) {B : ℝ≥0∞}
    (hB : B ≠ ∞) (hb : ∀ i, U i ≤ B) (h : ∀ i, U i ≤ D i + q * U (i+1)) (j : ℤ) :
    U j ≤ ∑' k : ℕ, q^k * D (j+(k:ℤ)) := by
  have hfin (n : ℕ) : U j ≤ (∑ k ∈ Finset.range n, q^k * D (j+(k:ℤ))) + q^n * U (j+(n:ℤ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ih.trans
      calc
        _ ≤ (∑ k ∈ Finset.range n, q^k * D (j+(k:ℤ))) + q^n *
              (D (j+(n:ℤ)) + q * U ((j+(n:ℤ))+1)) :=
          add_le_add_right (mul_le_mul_right (h _) _) _
        _ = _ := by rw [Finset.sum_range_succ, mul_add,pow_succ]; simp only [Nat.cast_succ]; ac_rfl
  let S := ∑' k : ℕ, q^k * D (j+(k:ℤ))
  have hsmall : Tendsto (fun n : ℕ => q^n * B) atTop (𝓝 0) := by
    have he := (ENNReal.continuous_const_mul hB).continuousAt.tendsto.comp
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    simpa only [Function.comp_def,mul_comm B,zero_mul,mul_zero] using he
  have hlim := (tendsto_const_nhds (x := S)).add hsmall
  have ht : Tendsto (fun n : ℕ => S + q^n * B) atTop (𝓝 S) := by
    simpa only [Pi.add_apply,add_zero] using hlim
  apply ge_of_tendsto' ht
  intro n
  exact (hfin n).trans (add_le_add (ENNReal.sum_le_tsum _) (mul_le_mul_right (hb _) _))

private theorem weighted_shift (d : ℤ → ℝ≥0∞) {k : ℤ} (hk : 0 ≤ k) :
    (∑' j : ℤ, weight j * d (j+k)) ≤ ∑' j, weight j * d j := by
  have hw (j : ℤ) : weight j ≤ weight (j+k) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.sqrt_le_sqrt
    apply zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    omega
  exact (ENNReal.tsum_le_tsum fun j => mul_le_mul_left (hw j) (d (j+k))).trans_eq
    ((Equiv.addRight k).tsum_eq (fun j => weight j * d j))

theorem radial_contraction_lt_one : (3/4 : ℝ≥0∞) < 1 :=
  (ENNReal.div_lt_iff (.inl (by norm_num)) (.inl (by norm_num))).mpr (by norm_num)

/-- Sum over all output annuli after the spatial-to-time estimate. -/
theorem outward_source_sum (U G : ℤ → ℝ≥0∞)
    (h : ∀ j, U j ≤ ∑' k : ℕ, (3/4 : ℝ≥0∞)^k * (G (j+(k:ℤ)) + G (j+(k:ℤ)+1))) :
    (∑' j : ℤ, weight j * U j) ≤ 8 * ∑' i, weight i * G i := by
  let Z := ∑' i, weight i * G i
  let term (k : ℕ) (j : ℤ) := weight j * (G (j+(k:ℤ)) + G (j+(k:ℤ)+1))
  have hc (k : ℕ) : (∑' j, term k j) ≤ Z + Z := by
    simp only [term,mul_add,ENNReal.tsum_add]
    exact add_le_add (weighted_shift G (k := (k:ℤ)) (by positivity))
      (by simpa only [add_assoc] using weighted_shift G (k := (k:ℤ)+1) (by positivity))
  calc
    _ ≤ ∑' j : ℤ, weight j * ∑' k : ℕ, (3/4 : ℝ≥0∞)^k * (G (j+(k:ℤ)) + G (j+(k:ℤ)+1)) :=
      ENNReal.tsum_le_tsum fun j => mul_le_mul_right (h j) _
    _ = ∑' k : ℕ, (3/4 : ℝ≥0∞)^k * ∑' j, term k j := by
      simp_rw [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro k
      apply tsum_congr
      intro j
      exact mul_left_comm _ _ _
    _ ≤ ∑' k : ℕ, (3/4 : ℝ≥0∞)^k * (Z+Z) :=
      ENNReal.tsum_le_tsum fun k => mul_le_mul_right (hc k) _
    _ = _ := by
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric,← two_mul]
      change (1-(3/4:ℝ≥0∞))⁻¹ * (2*Z) = 8*Z
      rw [← mul_assoc]
      congr 1
      have hsub : (1 - (3/4 : ℝ≥0∞)) ≠ 0 := (tsub_pos_of_lt radial_contraction_lt_one).ne'
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by norm_num)).mp
      norm_num [ENNReal.toReal_mul,ENNReal.toReal_div,
        ENNReal.toReal_sub_of_le radial_contraction_lt_one.le ENNReal.one_ne_top]

end ChaplyginBlowup.Dyadic
