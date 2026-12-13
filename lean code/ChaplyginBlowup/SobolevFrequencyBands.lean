import ChaplyginBlowup.SobolevTrajectory
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Dyadic frequency bands for the physical Bessel weight in the
real-order Sobolev composition estimate. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace ChaplyginBlowup.Sobolev

/-- The (j)-th band uses a half-open range of the physical frequency weight. -/
def sobolevFrequencyBand (j : ℕ) : Set Space :=
  (weight 1) ⁻¹' Ico ((2:ℝ)^j) ((2:ℝ)^(j+1))

private theorem besselRadius_continuous : Continuous (weight 1) := by
  have scale : Continuous (fun ξ : Space => (2*Real.pi) • ξ) :=
    (continuous_const : Continuous (fun _ : Space => (2*Real.pi : ℝ))).smul continuous_id
  have base : Continuous (fun ξ : Space => 1+‖(2*Real.pi) • ξ‖^2) :=
    continuous_const.add (scale.norm.pow 2)
  exact base.rpow_const fun _ => Or.inl (by positivity)

private theorem one_le_besselRadius (ξ : Space) : 1 ≤ weight 1 ξ :=
  Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)

theorem measurableSet_sobolevFrequencyBand (j : ℕ) : MeasurableSet (sobolevFrequencyBand j) :=
  measurableSet_Ico.preimage besselRadius_continuous.measurable

theorem iUnion_sobolevFrequencyBand : ⋃ j, sobolevFrequencyBand j = univ := by
  apply eq_univ_of_forall
  intro ξ
  have grow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have h : ∃ k : ℕ, weight 1 ξ < (2:ℝ)^k :=
    (grow.eventually (eventually_gt_atTop (weight 1 ξ))).exists
  have highest := Nat.find_spec h
  have hp : 0 < Nat.find h := Nat.pos_of_ne_zero fun h₀ => by
    rw [h₀,pow_zero] at highest
    exact (not_lt_of_ge (one_le_besselRadius ξ)) highest
  let j := Nat.find h-1
  have hj : j+1 = Nat.find h := by dsimp only [j]; omega
  refine mem_iUnion.mpr ⟨j,?_⟩
  change (2:ℝ)^j ≤ weight 1 ξ ∧ weight 1 ξ < (2:ℝ)^(j+1)
  constructor
  · by_contra! hn
    have smallest := Nat.find_min' h hn
    omega
  · rw [hj]
    exact highest

theorem pairwiseDisjoint_sobolevFrequencyBand :
    Pairwise (Disjoint on sobolevFrequencyBand) := by
  intro i j hij
  suffices ordered : ∀ {i j : ℕ}, i < j → Disjoint (sobolevFrequencyBand i) (sobolevFrequencyBand j) by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ordered h
    · exact (ordered h).symm
  intro i j h
  apply Set.disjoint_left.mpr
  intro ξ hi hj
  have hPow : (2:ℝ)^(i+1) ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) h
  exact (not_lt_of_ge (hPow.trans hj.1)) hi.2

private theorem weight_eq_besselRadius_rpow (s : ℝ) (ξ : Space) :
    weight s ξ = (weight 1 ξ)^s := by
  unfold weight
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem continuous_weight (s : ℝ) : Continuous (weight s) := by
  have h : Continuous (fun ξ => (weight 1 ξ)^s) :=
    besselRadius_continuous.rpow_const fun ξ => Or.inl
      (zero_lt_one.trans_le (one_le_besselRadius ξ)).ne'
  exact h.congr fun ξ => (weight_eq_besselRadius_rpow s ξ).symm

theorem weight_sq (s : ℝ) (ξ : Space) : (weight s ξ)^2 = weight (2*s) ξ := by
  rw [weight_eq_besselRadius_rpow,weight_eq_besselRadius_rpow (2*s),
    ← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans (one_le_besselRadius ξ))]
  congr 1
  ring

/-- The actual Fourier weight agrees with its dyadic value up to the
single factor (2^s) throughout the full band. -/
theorem weight_bounds_on_sobolevFrequencyBand {s : ℝ} (hs : 0 ≤ s) {k : ℕ} {ξ : Space}
    (hx : ξ ∈ sobolevFrequencyBand k) :
    (2:ℝ)^(s*(k:ℝ)) ≤ weight s ξ ∧ weight s ξ ≤ (2:ℝ)^s*(2:ℝ)^(s*(k:ℝ)) := by
  have scale (k : ℕ) : ((2:ℝ)^k)^s = (2:ℝ)^(s*(k:ℝ)) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num),mul_comm (k:ℝ)]
  rw [weight_eq_besselRadius_rpow]
  refine ⟨(scale k).symm.le.trans (Real.rpow_le_rpow (by positivity) hx.1 hs),?_⟩
  refine (Real.rpow_le_rpow (zero_le_one.trans (one_le_besselRadius ξ)) hx.2.le hs).trans_eq ?_
  rw [scale,← Real.rpow_add (by norm_num),Nat.cast_succ]
  congr 1
  ring

/-- Recover the weighted Fourier integral from the square-sum of physical
dyadic frequency bands. -/
theorem sobolevFrequencyBand_lintegral_bounds {s : ℝ} (hs : 0 ≤ s) (g : Space → ℝ≥0∞) :
    let band (k : ℕ) := ENNReal.ofReal ((2:ℝ)^((2*s)*(k:ℝ)))*
      ∫⁻ ξ in sobolevFrequencyBand k, g ξ ∂(volume : Measure Space)
    let whole := ∫⁻ ξ, ENNReal.ofReal (weight (2*s) ξ)*g ξ ∂(volume : Measure Space)
    (∑' k, band k) ≤ whole ∧ whole ≤ ENNReal.ofReal ((2:ℝ)^(2*s))*(∑' k, band k) := by
  intro band whole
  let W (ξ : Space) := ENNReal.ofReal (weight (2*s) ξ)*g ξ
  have split : whole = ∑' k, ∫⁻ ξ in sobolevFrequencyBand k, W ξ ∂(volume : Measure Space) := by
    have h := lintegral_iUnion (μ := (volume : Measure Space))
      measurableSet_sobolevFrequencyBand pairwiseDisjoint_sobolevFrequencyBand W
    simpa only [iUnion_sobolevFrequencyBand, Measure.restrict_univ] using h
  have low (k : ℕ) : band k ≤ ∫⁻ ξ in sobolevFrequencyBand k, W ξ ∂(volume : Measure Space) := by
    dsimp only [band]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (measurableSet_sobolevFrequencyBand k)
    intro ξ hξ
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (weight_bounds_on_sobolevFrequencyBand (mul_nonneg zero_le_two hs) hξ).1) le_rfl
  have high (k : ℕ) : (∫⁻ ξ in sobolevFrequencyBand k, W ξ ∂(volume : Measure Space)) ≤
        ENNReal.ofReal ((2:ℝ)^(2*s))*band k := by
    dsimp only [band]
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (measurableSet_sobolevFrequencyBand k)
    intro ξ hξ
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (weight_bounds_on_sobolevFrequencyBand (mul_nonneg zero_le_two hs) hξ).2) le_rfl
  exact ⟨(ENNReal.tsum_le_tsum low).trans_eq split.symm,
    split.le.trans ((ENNReal.tsum_le_tsum high).trans_eq ENNReal.tsum_mul_left)⟩

end ChaplyginBlowup.Sobolev
