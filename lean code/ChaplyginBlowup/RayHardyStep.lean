import ChaplyginBlowup.TestSobolev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Compare the values of a potential at x and 2x on the same ray in the annular Hardy estimate. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Hardy
open Helmholtz

private theorem unit_interval_square (d : ℝ → ℝ) (hd : Continuous d) :
    (∫ s in (1:ℝ)..2, d s)^2 ≤ ∫ s in (1:ℝ)..2, (d s)^2 := by
  let m := ∫ s in (1:ℝ)..2, d s
  have hi : IntervalIntegrable (fun s => d s ^ 2 - (2*m) * d s) volume (1:ℝ) 2 :=
    ((hd.pow 2).sub (continuous_const.mul hd)).intervalIntegrable _ _
  have hpos : 0 ≤ ∫ s in (1:ℝ)..2, (d s - m)^2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) fun s => sq_nonneg _
  have he : (∫ s in (1:ℝ)..2, (d s - m)^2) =
      (∫ s in (1:ℝ)..2, d s^2) - (2*m)*m + m^2 := by
    calc
      _ = ∫ s in (1:ℝ)..2, (d s^2 - (2*m)* d s) + m^2 :=
        intervalIntegral.integral_congr (fun s _ => by ring)
      _ = _ := by
        rw [intervalIntegral.integral_add hi intervalIntegrable_const,
          intervalIntegral.integral_sub (f := fun s => d s ^ 2) (g := fun s => (2*m)*d s)
            ((hd.pow 2).intervalIntegrable _ _) ((continuous_const.mul hd).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        change _ - (2*m)*m + (2-1:ℝ) • m^2 = _
        norm_num
  rw [he] at hpos
  change m^2 ≤ _
  linarith

theorem radial_step_sq (φ : ScalarTest) (x : Space) :
    ((φ ((2:ℝ) • x) - φ x) / ‖x‖)^2 ≤ ∫ s in (1:ℝ)..2, ‖gradient φ (s • x)‖^2 := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ x
  let d (s : ℝ) := fderiv ℝ (φ : Space → ℝ) (s • x) x
  have hd : Continuous d := (φ.contDiff.continuous_fderiv_apply (by simp)).comp
    (L.continuous.prodMk continuous_const)
  have hdiff (s : ℝ) : HasDerivAt (fun r : ℝ => φ (r • x)) (d s) s := by
    have h := ((φ.contDiff.differentiable (by simp) (L s)).hasFDerivAt.comp s L.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def,L,d,ContinuousLinearMap.toSpanSingleton_apply] using! h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1:ℝ)) (b := 2)
    (fun s _ => hdiff s) (hd.intervalIntegrable _ _)
  simp only [one_smul] at hFTC
  rw [← hFTC, ← intervalIntegral.integral_div]
  apply (unit_interval_square (fun s => d s / ‖x‖) (hd.div_const _)).trans
  have hg : Continuous (fun s : ℝ => gradient φ (s • x)) :=
    ((InnerProductSpace.toDual ℝ Space).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))).comp
      L.continuous
  apply intervalIntegral.integral_mono_on (by norm_num) (((hd.div_const _).pow 2).intervalIntegrable _ _)
    ((hg.norm.pow 2).intervalIntegrable _ _)
  intro s _
  have hb : |d s| ≤ ‖gradient φ (s • x)‖ * ‖x‖ := by
    change |fderiv ℝ (φ : Space → ℝ) (s • x) x| ≤ _
    rw [← inner_gradient_left]
    exact abs_real_inner_le_norm _ _
  have hratio : |d s / ‖x‖| ≤ ‖gradient φ (s • x)‖ := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [abs_div, abs_of_nonneg (norm_nonneg _)]
      exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr hb
  change (d s / ‖x‖)^2 ≤ ‖gradient φ (s • x)‖^2
  rw [← sq_abs (d s / ‖x‖)]
  exact pow_le_pow_left₀ (abs_nonneg _) hratio 2

end ChaplyginBlowup.Hardy
