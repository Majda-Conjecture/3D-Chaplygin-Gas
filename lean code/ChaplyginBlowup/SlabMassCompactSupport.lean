import ChaplyginBlowup.LagrangianChangeOfVariables
import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Compactly supported tests in the actual density-weighted space. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

theorem slabMassMeasure_isFiniteMeasureOnCompacts {T C : ℝ} {ρ : SpaceTime → ℝ}
    (hC : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ z ≤ C) :
    IsFiniteMeasureOnCompacts (slabMassMeasure T ρ) := by
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hbrep : (ENNReal.ofReal ∘ ρ) ≤ᵐ[slabVolume T] (fun _ => ENNReal.ofReal C) := by
    filter_upwards [ae_restrict_mem hS] with z hz
    exact ENNReal.ofReal_le_ofReal (hC z hz)
  have hbound := withDensity_mono hbrep
  rw [withDensity_const] at hbound
  let _ : IsFiniteMeasureOnCompacts (slabVolume T) := by
    unfold slabVolume
    infer_instance
  constructor
  intro K hK
  refine ((Measure.le_iff'.mp hbound) K).trans_lt ?_
  rw [Measure.smul_apply, smul_eq_mul]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hK.measure_ne_top (μ := slabVolume T)))

/-- Smooth compactly supported physical tests are square integrable in the
actual mass measure under a uniform upper density bound. -/
theorem memLp_slabMass_of_compactSupport {T C : ℝ} {ρ : SpaceTime → ℝ}
    (hC : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), ρ z ≤ C)
    {E : Type*} [NormedAddCommGroup E] {f : SpaceTime → E}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    MemLp f 2 (slabMassMeasure T ρ) := by
  let _ := slabMassMeasure_isFiniteMeasureOnCompacts hC
  exact hf.memLp_of_hasCompactSupport hfc

end ChaplyginBlowup.Acoustic
