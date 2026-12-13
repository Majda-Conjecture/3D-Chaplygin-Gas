import ChaplyginBlowup.SlabOrdinarySource
import ChaplyginBlowup.RadialEnvelope

/-! Outside the unit ball, `LE*` controls the spacetime L² norm and hence the ordinary source norm on finite time intervals. -/
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic
open Acoustic Helmholtz

variable {E : Type*} [NormedAddCommGroup E]

def spatialExterior (u : SpaceTime → E) : SpaceTime → E :=
  {z : SpaceTime | 1 ≤ ‖z.2‖}.indicator u

theorem measurableSet_spatialExterior : MeasurableSet {z : SpaceTime | 1 ≤ ‖z.2‖} :=
  measurableSet_le measurable_const continuous_snd.norm.measurable

/-- The annuli of radius at least one have weights at least one. This converts
the summable LE* contributions to the square-summable L² contributions. -/
theorem spatialExterior_memLp {τ : Measure ℝ} {u : SpaceTime → E}
    (hu : AEStronglyMeasurable u (τ.prod volume)) (hf : sourceNorm τ u ≠ ⊤) :
    MemLp (spatialExterior u) 2 (τ.prod volume) := by
  let U := spatialExterior u
  let M := sourceNorm τ u
  let A (j : ℤ) := weight j * shellL2 τ u j
  have hrmono : Monotone radius := fun _ _ hj => zpow_le_zpow_right₀ (by norm_num) hj
  have hrzero : radius 0 = 1 := by simp [radius]
  have hm (j : ℤ) : shellL2 τ U j ≤ A j := by
    by_cases hj : 0 ≤ j
    · have hr : 1 ≤ radius j := hrzero ▸ hrmono hj
      have hw : (1 : ℝ≥0∞) ≤ weight j := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (by simpa using hr))
      have hs : shellL2 τ U j ≤ shellL2 τ u j := by
        apply eLpNorm_mono
        intro z
        by_cases hz : z ∈ {z : SpaceTime | 1 ≤ ‖z.2‖} <;> simp [U, spatialExterior, hz]
      exact hs.trans (by simpa only [one_mul] using mul_le_mul_left hw (shellL2 τ u j))
    · have hr : radius (j+1) ≤ 1 := hrzero ▸ hrmono (show j+1 ≤ 0 by omega)
      have he : U =ᵐ[(τ.prod (volume : Measure Space)).restrict (cylinder j)] (0 : SpaceTime → E) := by
        filter_upwards [ae_restrict_mem (measurable_snd (shell_measurable j))] with z hz
        have hz' : ‖z.2‖ < radius (j+1) := hz.2
        have hout : z ∉ {y : SpaceTime | 1 ≤ ‖y.2‖} := not_le_of_gt (hz'.trans_le hr)
        exact indicator_of_notMem hout u
      rw [shellL2, eLpNorm_congr_ae he, eLpNorm_zero]
      exact bot_le
  have ha (j : ℤ) : A j ≤ M := ENNReal.le_tsum j
  have hL : (eLpNorm U 2 (τ.prod volume))^2 ≤ M * M := by
    rw [← shell_square_sum τ U]
    calc
      _ ≤ ∑' j : ℤ, M * A j := ENNReal.tsum_le_tsum (fun j => by
        rw [pow_two]
        exact mul_le_mul' ((hm j).trans (ha j)) (hm j))
      _ = _ := by rw [ENNReal.tsum_mul_left]; rfl
  exact ⟨hu.indicator measurableSet_spatialExterior, lt_top_iff_ne_top.mpr (fun h => by
    have hfin := ENNReal.mul_lt_top hf.lt_top hf.lt_top
    rw [h] at hL
    exact (not_le_of_gt hfin) (by simpa using hL))⟩

theorem spatialExterior_ordinary_extend_finite {I : Set ℝ} [IsFiniteMeasure ((volume : Measure ℝ).restrict I)]
    (hI : MeasurableSet I) {u : SpaceTime → E}
    (hu : AEStronglyMeasurable u ((volume.restrict I).prod volume))
    (hf : sourceNorm (volume.restrict I) u ≠ ⊤) :
    ordinaryNorm volume (spatialExterior (extendTime I u)) ≠ ⊤ := by
  have hcomm : spatialExterior (extendTime I u) = extendTime I (spatialExterior u) := by
    funext z
    by_cases ht : z.1 ∈ I <;> by_cases hx : 1 ≤ ‖z.2‖ <;> simp [spatialExterior, extendTime, ht, hx]
  rw [hcomm, ordinaryNorm_time_indicator I hI]
  have hLp := spatialExterior_memLp hu hf
  have hbd := mixed_l1l2_le_spacetime_l2 hLp.1
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)) hLp.2.ne) hbd

end ChaplyginBlowup.Dyadic
