import ChaplyginBlowup.TimeL2OnSubinterval

/-! Concatenate actual Bochner L² representatives over adjacent intervals. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

theorem timeMeasure_append {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    timeMeasure (b+d) = timeMeasure b + (volume : Measure ℝ).restrict (Ioc b (b+d)) := by
  rw [timeMeasure,timeMeasure,← Ioc_union_Ioc_eq_Ioc hb (le_add_of_nonneg_right hd),
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

set_option maxHeartbeats 2500000 in
theorem exists_timeL2_append {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (X : TimeL2 b E) (Y : TimeL2 d E) :
    ∃ Z : TimeL2 (b+d) E, ((Z : ℝ → E) =ᵐ[timeMeasure b] X) ∧
      ((fun s : ℝ => Z (b+s)) =ᵐ[timeMeasure d] (Y : ℝ → E)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc b (b+d))
  let f (t : ℝ) := if t ≤ b then X t else Y (t-b)
  have hX : f =ᵐ[timeMeasure b] (X : ℝ → E) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := b))]
      with t ht
    exact if_pos ht.2
  have hY : f =ᵐ[ν] fun t => Y (t-b) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := b) (b := b+d))]
      with t ht
    exact if_neg ht.1.not_ge
  have hShift : MeasurePreserving (MeasurableEquiv.addLeft b) (timeMeasure d) ν :=
    measurePreserving_timeMeasure_add b d
  have hBack : MeasurePreserving (fun t : ℝ => t-b) ν (timeMeasure d) := by
    have he : (⇑(MeasurableEquiv.addLeft b).symm : ℝ → ℝ) = fun t => t-b := by
      funext t
      change -b+t = t-b
      exact neg_add_eq_sub _ _
    rw [← he]
    exact hShift.symm (MeasurableEquiv.addLeft b)
  have hmX : MemLp f 2 (timeMeasure b) := (memLp_congr_ae hX).mpr (Lp.memLp X)
  have hmY : MemLp f 2 ν := (memLp_congr_ae hY).mpr ((Lp.memLp Y).comp_measurePreserving hBack)
  have hm : MemLp f 2 (timeMeasure (b+d)) := by
    rw [timeMeasure_append hb hd]
    refine ⟨aestronglyMeasurable_add_measure_iff.mpr ⟨hmX.1,hmY.1⟩,?_⟩
    have he (μ : Measure ℝ) : eLpNorm f 2 μ = (∫⁻ t, ‖f t‖ₑ ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      norm_num
    rw [he,lintegral_add_measure]
    have hInt {μ : Measure ℝ} (h : MemLp f 2 μ) : (∫⁻ t, ‖f t‖ₑ ^ (2:ℝ) ∂μ) < ⊤ := by
      have hFin := h.eLpNorm_lt_top
      rw [he] at hFin
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp hFin
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.mpr ⟨hInt hmX,hInt hmY⟩).ne
  let Z := hm.toLp f
  let z : ℝ → E := Z
  have hZ : z =ᵐ[timeMeasure (b+d)] f := hm.coeFn_toLp
  have hEq : timeMeasure (b+d) = timeMeasure b + ν := timeMeasure_append hb hd
  have hLeL : timeMeasure b ≤ timeMeasure (b+d) := by rw [hEq]; exact Measure.le_add_right le_rfl
  have hLeR : ν ≤ timeMeasure (b+d) := by rw [hEq]; exact Measure.le_add_left le_rfl
  have hZL : z =ᵐ[timeMeasure b] f := ae_mono hLeL hZ
  have hZR : z =ᵐ[ν] f := ae_mono hLeR hZ
  refine ⟨Z,hZL.trans hX,?_⟩
  filter_upwards [hShift.quasiMeasurePreserving.ae (hZR.trans hY)] with s hs
  have he : Z (b+s) = Y (b+s-b) := hs
  simpa only [add_sub_cancel_left] using he

end ChaplyginBlowup.TimeSobolev
