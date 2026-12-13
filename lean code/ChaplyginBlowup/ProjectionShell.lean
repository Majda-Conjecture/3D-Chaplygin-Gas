import ChaplyginBlowup.DyadicDecay
import ChaplyginBlowup.Helmholtz
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Restrict the input to one annulus at a time and estimate its orthogonal projection on neighboring annuli. -/
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic
open Helmholtz

def restrictInput (i : ℤ) (H : Fields volume) : Fields volume :=
  ((Lp.memLp H).indicator (shell_measurable i)).toLp ((shell i).indicator H)

theorem restrictInput_ae (i : ℤ) (H : Fields volume) :
    (restrictInput i H : Space → Space) =ᵐ[volume] (shell i).indicator H :=
  ((Lp.memLp H).indicator (shell_measurable i)).coeFn_toLp

theorem restrictInput_enorm (i : ℤ) (H : Fields volume) :
    ‖restrictInput i H‖ₑ = eLpNorm H 2 (volume.restrict (shell i)) := by
  rw [restrictInput, Lp.enorm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict (shell_measurable i)]

theorem restricted_projection_le (i j : ℤ) (H : Fields volume) :
    eLpNorm (projection volume (restrictInput i H)) 2 (volume.restrict (shell j)) ≤
      eLpNorm H 2 (volume.restrict (shell i)) := by
  calc
    _ ≤ eLpNorm (projection volume (restrictInput i H)) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = ‖projection volume (restrictInput i H)‖ₑ := (Lp.enorm_def _).symm
    _ ≤ ‖restrictInput i H‖ₑ := by
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (projection_bound (restrictInput i H))
    _ = _ := restrictInput_enorm i H

private theorem adjacent_ratio {i j : ℤ} (h : i-1 ≤ j ∧ j ≤ i+1) : 1/2 ≤ sizeRatio i j := by
  have hm : Monotone radius := fun _ _ hk => zpow_le_zpow_right₀ (by norm_num) hk
  have h₁ : radius i ≤ 2 * radius j :=
    (hm (by omega : i ≤ j+1)).trans_eq (radius_succ j)
  have h₂ : radius j ≤ 2 * radius i := (hm h.2).trans_eq (radius_succ i)
  have hp : 0 < max (radius i) (radius j) := (radius_pos i).trans_le (le_max_left _ _)
  unfold sizeRatio
  rw [le_div_iff₀ hp]
  rcases le_total (radius i) (radius j) with hij | hji
  · rw [min_eq_left hij, max_eq_right hij]
    linarith
  · rw [min_eq_right hji, max_eq_left hji]
    linarith

/-- The bound in terms of the ratio of the radii also holds when the input and output annuli coincide or are adjacent. -/
theorem adjacent_projection {i j : ℤ} (h : i-1 ≤ j ∧ j ≤ i+1) (H : Fields volume) :
    eLpNorm (projection volume (restrictInput i H)) 2 (volume.restrict (shell j)) ≤
      ENNReal.ofReal ((256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3) *
        eLpNorm H 2 (volume.restrict (shell i)) := by
  have hr := adjacent_ratio h
  have hs : (1/2 : ℝ) ≤ Real.sqrt (sizeRatio i j) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hc : (1:ℝ) ≤ (256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3 := by
    linarith [pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hs 3]
  have hc' : (1:ℝ≥0∞) ≤ ENNReal.ofReal ((256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc
  exact (restricted_projection_le i j H).trans (le_mul_of_one_le_left' hc')

end ChaplyginBlowup.Dyadic
