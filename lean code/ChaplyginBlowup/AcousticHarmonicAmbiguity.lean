import ChaplyginBlowup.HarmonicScaling
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The potential equation has no harmonic integration term in L² + L⁶.
This is applied after integrating the weak vector equation against a time test. -/

noncomputable section

open MeasureTheory Laplacian Metric Set Filter
open scoped Laplacian ENNReal Pointwise Topology

namespace ChaplyginBlowup.LocalHarmonic

open Helmholtz Newtonian VectorPotential

private theorem ball_toReal_volume {R : ℝ} (hR : 0 < R) :
    (volume (ball (0 : Space) R)).toReal = R^3 * (volume (ball (0 : Space) 1)).toReal := by
  have hq : R • ball (0 : Space) 1 = ball (0 : Space) R := by
    simpa only [smul_zero,Real.norm_of_nonneg hR.le,mul_one] using smul_ball hR.ne' (0 : Space) 1
  rw [← hq,Measure.addHaar_smul_of_nonneg volume hR.le,ENNReal.toReal_mul]
  simp only [finrank_euclideanSpace_fin,ENNReal.toReal_ofReal (pow_nonneg hR.le _)]

private theorem lpNorm_ball_le {f : Space → ℝ} {p : ℝ≥0∞} (hf : MemLp f p volume) (R : ℝ) :
    lpNorm f p (volume.restrict (ball (0 : Space) R)) ≤ lpNorm f p volume := by
  rw [← toReal_eLpNorm (hf.restrict _).aestronglyMeasurable,← toReal_eLpNorm hf.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

private theorem lpNorm_two_ball_le_six {b : Space → ℝ} (hb : MemLp b 6 volume)
    {R : ℝ} (hR : 0 < R) :
    lpNorm b 2 (volume.restrict (ball (0 : Space) R)) ≤
      lpNorm b 6 volume * (R * (volume (ball (0 : Space) 1)).toReal ^ (1/3 : ℝ)) := by
  let μ := (volume : Measure Space).restrict (ball 0 R)
  let _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have h₆ : MemLp b 6 μ := hb.restrict _
  have h₂ := h₆.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 6)
  have hV : μ univ ≠ (∞ : ℝ≥0∞) := measure_ne_top _ _
  have hVol : (μ univ).toReal ^ (1/3 : ℝ) =
      R * (volume (ball (0 : Space) 1)).toReal ^ (1/3 : ℝ) := by
    rw [Measure.restrict_apply_univ,ball_toReal_volume hR,Real.mul_rpow (pow_nonneg hR.le _) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast_mul hR.le,show (↑(3:ℕ):ℝ)*(1/3)=1 by norm_num,Real.rpow_one]
  have hB := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 2) (q := 6)
    (by norm_num) h₆.aestronglyMeasurable
  have hExp : (1 / (2:ℝ≥0∞).toReal - 1 / (6:ℝ≥0∞).toReal) = (1/3:ℝ) := by norm_num
  rw [hExp] at hB
  have hTop : eLpNorm b 6 μ * (μ univ) ^ (1/3 : ℝ) ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top h₆.eLpNorm_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hV).ne
  calc
    _ ≤ lpNorm b 6 μ * ((μ univ).toReal ^ (1/3:ℝ)) := by
      rw [← toReal_eLpNorm h₂.aestronglyMeasurable,← toReal_eLpNorm h₆.aestronglyMeasurable,
        ENNReal.toReal_rpow,← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono hTop hB
    _ ≤ _ := by
      rw [hVol]
      exact mul_le_mul_of_nonneg_right (lpNorm_ball_le hb R)
        (mul_nonneg hR.le (Real.rpow_nonneg ENNReal.toReal_nonneg _))

private theorem laplacian_eq_zero_off_support (φ : ScalarTest) {x : Space}
    (h : x ∉ tsupport (φ : Space → ℝ)) : Δ (φ : Space → ℝ) x = 0 := by
  rw [laplacian_eq_coordinate_sum φ φ.contDiff]
  apply Finset.sum_eq_zero
  intro i _
  by_contra hi
  have hmem := subset_tsupport (partialDerivative (partialDerivative φ i) i)
    (show x ∈ Function.support (partialDerivative (partialDerivative φ i) i) from hi)
  exact h ((tsupport_fderiv_apply_subset ℝ (axis i))
    ((tsupport_fderiv_apply_subset ℝ (axis i)) hmem))

set_option maxHeartbeats 6500000 in
theorem harmonic_L2_add_L6_ae_zero {a b : Space → ℝ}
    (ha : MemLp a 2 volume) (hb : MemLp b 6 volume)
    (hH : WeaklyHarmonicOn univ (a+b)) : a+b =ᵐ[volume] 0 := by
  let v := (volume (ball (0 : Space) 1)).toReal ^ (1/3:ℝ)
  let M := lpNorm a 2 volume + v * lpNorm b 6 volume
  have hB (R : ℝ) (hR : 1 ≤ R) :
      ∀ᵐ x ∂(volume : Measure Space), x ∈ closedBall (0:Space) (R/16) →
        (a x+b x)^2 ≤ (interiorConstant^2*M^2)/R := by
    have hR₀ : 0 < R := zero_lt_one.trans_le hR
    let I := ball (0:Space) R
    let μ := (volume : Measure Space).restrict I
    let f := I.indicator (a+b)
    let _ : IsFiniteMeasure μ := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩
    have ha₂ : MemLp a 2 μ := ha.restrict _
    have hb₆ : MemLp b 6 μ := hb.restrict _
    have hSum := ha₂.add (hb₆.mono_exponent (by norm_num : (2:ℝ≥0∞) ≤ 6))
    have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict measurableSet_ball).2 hSum
    have hH' : WeaklyHarmonicOn I f := by
      intro φ hφ
      refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (hH φ (subset_univ _))
      by_cases hx : x ∈ I
      · simp only [f,indicator_of_mem hx]
      · rw [laplacian_eq_zero_off_support φ (fun h => hx (hφ h)),mul_zero,mul_zero]
    have hN : lpNorm f 2 volume ≤ R*M := calc
      _ = lpNorm (a+b) 2 μ := by
        rw [← toReal_eLpNorm hf.aestronglyMeasurable,← toReal_eLpNorm hSum.aestronglyMeasurable]
        exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball)
      _ ≤ lpNorm a 2 μ + lpNorm b 2 μ := lpNorm_add_le ha₂ (by norm_num)
      _ ≤ lpNorm a 2 volume + lpNorm b 6 volume * (R*v) :=
        add_le_add (lpNorm_ball_le ha R) (lpNorm_two_ball_le_six hb hR₀)
      _ ≤ R*M := by dsimp only [M]; nlinarith only [mul_le_mul_of_nonneg_right hR (lpNorm_nonneg (f := a) (p := 2) (μ := volume))]
    filter_upwards [scaled_component_bound f hf hR₀ hH'] with x hx hxB
    have hxI : x ∈ I := closedBall_subset_ball (by linarith) hxB
    have hS := (hx hxB).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lpNorm_nonneg hN 2) (by positivity))
    rw [show f x = a x+b x by simp only [f,indicator_of_mem hxI,Pi.add_apply]] at hS
    refine hS.trans_eq ?_
    field_simp [hR₀.ne'] <;> ring
  let R (n : ℕ) := (n:ℝ)+1
  filter_upwards [ae_all_iff.mpr (fun n => hB (R n) (by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]))] with x hx
  have hlim : Tendsto (fun n => (interiorConstant^2*M^2)/R n) atTop (𝓝 0) := by
    simpa only [R,div_eq_mul_inv,one_mul,mul_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (interiorConstant^2*M^2))
  have hz : (a x+b x)^2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    obtain ⟨N,hN⟩ := exists_nat_ge (16*‖x‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply hx n
    rw [mem_closedBall,dist_zero_right]
    have hcast : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
    dsimp only [R]
    linarith only [hN,hcast]
  change a x + b x = 0
  exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))

end ChaplyginBlowup.LocalHarmonic
