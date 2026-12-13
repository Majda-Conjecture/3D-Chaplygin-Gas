import ChaplyginBlowup.AcousticTimeSubinterval
import ChaplyginBlowup.TimeL2Append

/-! Restrict closed traces and time null sets to the same translated slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

theorem ae_timeMeasure_add_of_ae {T b d : ℝ} (hb : 0 ≤ b) (hbd : b+d ≤ T) {p : ℝ → Prop}
    (h : ∀ᵐ t ∂timeMeasure T, p t) : ∀ᵐ s ∂timeMeasure d, p (b+s) := by
  have hLe : (volume : Measure ℝ).restrict (Ioc b (b+d)) ≤ timeMeasure T := by
    apply Measure.restrict_mono
    · exact fun t ht => ⟨hb.trans_lt ht.1,ht.2.trans hbd⟩
    · exact le_rfl
  exact (measurePreserving_timeMeasure_add b d).quasiMeasurePreserving.ae (ae_mono hLe h)

theorem ae_timeMeasure_append_iff {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) {p : ℝ → Prop} :
    (∀ᵐ t ∂timeMeasure (b+d), p t) ↔
      (∀ᵐ t ∂timeMeasure b, p t) ∧ (∀ᵐ s ∂timeMeasure d, p (b+s)) := by
  rw [timeMeasure_append hb hd,ae_add_measure_iff,← (measurePreserving_timeMeasure_add b d).map_eq]
  exact and_congr_right fun _ => (measurableEmbedding_addLeft b).ae_map_iff

set_option maxHeartbeats 2400000 in
theorem traceToLp_comp_slabTimeEmbedding_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T b d : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b+d ≤ T) (U : Trace T E) :
    (traceToLp hd (U.comp (slabTimeEmbedding hb hbd)) : ℝ → E) =ᵐ[timeMeasure d]
      fun s => traceToLp hT U (b+s) := by
  let j := slabTimeEmbedding hb hbd
  have hU := ae_timeMeasure_add_of_ae (d := d) hb hbd (traceToLp_ae hT U)
  have hI : ∀ᵐ s ∂timeMeasure d, s ∈ Ioc (0:ℝ) d := ae_restrict_mem measurableSet_Ioc
  filter_upwards [traceToLp_ae hd (U.comp j),hU,hI] with s hLoc hGlob hs
  let t : Icc (0:ℝ) d := ⟨s,Ioc_subset_Icc_self hs⟩
  have ht : b+s ∈ Icc (0:ℝ) T := (j t).property
  change traceToLp hd (U.comp j) s = U (j (projIcc 0 d hd s)) at hLoc
  change traceToLp hT U (b+s) = U (projIcc 0 T hT (b+s)) at hGlob
  rw [projIcc_of_mem hd t.property] at hLoc
  rw [projIcc_of_mem hT ht] at hGlob
  exact hLoc.trans hGlob.symm

end ChaplyginBlowup.TimeSobolev
