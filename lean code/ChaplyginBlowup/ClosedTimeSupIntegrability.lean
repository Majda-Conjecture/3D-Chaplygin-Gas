import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.ProjIcc

/-! Integrate the actual spatial supremum of a continuous field on a
closed time slab. Positive measure of open sets identifies the ordinary
supremum with the spatial essential supremum. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Interval

namespace ChaplyginBlowup

theorem intervalIntegrable_lpNorm_top_of_closed_continuous
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsOpenPosMeasure] {T M : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) {F : ℝ × X → ℝ}
    (hF : ContinuousOn F (Icc 0 T ×ˢ (univ : Set X)))
    (bound : ∀ t ∈ Icc 0 T, ∀ x, |F (t,x)| ≤ M) :
    let size (t : ℝ) := lpNorm (fun x => F (t,x)) ∞ ν
    IntervalIntegrable size volume 0 T ∧ (∫ t in (0:ℝ)..T, size t) ≤ T*M := by
  intro size
  let G (z : ℝ × X) := F ((projIcc 0 T hT z.1 : ℝ),z.2)
  have hG : Continuous G := by
    have hProj : Continuous (projIcc 0 T hT) := continuous_projIcc
    have clamp : Continuous (fun z : ℝ × X => ((projIcc 0 T hT z.1 : ℝ),z.2)) :=
      (continuous_subtype_val.comp (hProj.comp continuous_fst)).prodMk continuous_snd
    exact hF.comp_continuous clamp (fun z => ⟨(projIcc 0 T hT z.1).property,mem_univ z.2⟩)
  let sizeG (t : ℝ) := lpNorm (fun x => G (t,x)) ∞ ν
  have contX (t : ℝ) : Continuous (fun x => G (t,x)) :=
    hG.comp (continuous_const.prodMk continuous_id)
  have supEq (t : ℝ) : eLpNorm (fun x => G (t,x)) ∞ ν = ⨆ x, ‖G (t,x)‖ₑ := by
    rw [eLpNorm_exponent_top,eLpNormEssSup]
    symm
    apply iSup_eq_essSup
    intro x r hx
    exact (isOpen_lt continuous_const (contX t).enorm).measure_ne_zero ν ⟨x,hx⟩
  have hLower : LowerSemicontinuous (fun t : ℝ => ⨆ x, ‖G (t,x)‖ₑ) := by
    simpa only [iSup_apply] using
      (lowerSemicontinuous_iSup (f := fun x : X => fun t : ℝ => ‖G (t,x)‖ₑ)
        (fun x => (hG.comp (continuous_id.prodMk continuous_const)).enorm.lowerSemicontinuous))
  have hSize : Measurable sizeG := by
    have eq : sizeG = fun t => (⨆ x, ‖G (t,x)‖ₑ).toReal := by
      funext t
      dsimp only [sizeG]
      rw [← supEq t,toReal_eLpNorm (contX t).aestronglyMeasurable]
    rw [eq]
    exact ENNReal.measurable_toReal.comp hLower.measurable
  have hSizeBound (t : ℝ) : sizeG t ≤ M := by
    have capped : eLpNorm (fun x => G (t,x)) ∞ ν ≤ ENNReal.ofReal M := by
      rw [eLpNorm_exponent_top]
      exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
        simpa only [G,Real.norm_eq_abs] using bound _ (projIcc 0 T hT t).property x)
    dsimp only [sizeG]
    rw [← toReal_eLpNorm (contX t).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top capped).trans_eq (ENNReal.toReal_ofReal hM)
  have integrableG : IntervalIntegrable sizeG volume 0 T :=
    (intervalIntegrable_const (c := M)).mono_fun' hSize.aestronglyMeasurable
      (Eventually.of_forall (fun t => by
        change ‖sizeG t‖ ≤ M
        have nonnegative : 0 ≤ sizeG t := lpNorm_nonneg
        rw [Real.norm_of_nonneg nonnegative]
        exact hSizeBound t))
  have same : EqOn sizeG size (Icc 0 T) := by
    intro t ht
    dsimp only [sizeG,size,G]
    rw [projIcc_of_mem hT ht]
  have integral : IntervalIntegrable size volume 0 T :=
    integrableG.congr (by rw [uIoc_of_le hT]; exact same.mono Ioc_subset_Icc_self)
  refine ⟨integral,?_⟩
  calc
    _ ≤ ∫ t in (0:ℝ)..T, M := by
      apply intervalIntegral.integral_mono_on hT integral (intervalIntegrable_const (c := M))
      intro t ht
      exact (same ht).symm.le.trans (hSizeBound t)
    _ = T*M := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

end ChaplyginBlowup
