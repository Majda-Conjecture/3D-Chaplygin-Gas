import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The continuous time representative has the same closed temporal support. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A closed time support of the almost-everywhere representative is a
support of its continuous trace, including at either endpoint. -/
theorem timeTrace_zero_off_closed {T : ℝ} (hT : 0 < T) (w : H1 (E := E) T)
    {K : Set ℝ} (hK : IsClosed K) (h : ∀ᵐ t ∂timeMeasure T, t ∉ K → (w : Graph T E).fst t = 0)
    (t : Icc (0 : ℝ) T) (ht : (t : ℝ) ∉ K) : trace hT w t = 0 := by
  let v := traceExtension hT.le (trace hT w)
  have hv : Continuous v := (trace hT w).continuous.comp continuous_projIcc
  have he : v t = trace hT w t := by
    change (trace hT w) (projIcc 0 T hT.le t) = _
    rw [projIcc_of_mem _ t.2]
  rw [← he]
  by_contra hnt
  let O := Kᶜ ∩ {t : ℝ | v t ≠ 0}
  have hO : IsOpen O :=
    hK.isOpen_compl.inter (isClosed_eq hv continuous_const).isOpen_compl
  have htO : (t : ℝ) ∈ O := ⟨ht, hnt⟩
  have hClosure : (t : ℝ) ∈ closure (Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
    exact t.property
  have hNonempty := (mem_closure_iff.mp hClosure) O hO htO
  have hPos : 0 < (volume : Measure ℝ) (O ∩ Ioo 0 T) :=
    (hO.inter isOpen_Ioo).measure_pos _ hNonempty
  have hNullAE : ∀ᵐ s ∂timeMeasure T, s ∉ O := by
    filter_upwards [trace_ae_eq hT w, h] with s hs hzs ho
    exact ho.2 (hs.symm.trans (hzs ho.1))
  have hNull : timeMeasure T O = 0 := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hNullAE
  have hSmall : timeMeasure T (O ∩ Ioo 0 T) = 0 := measure_mono_null inter_subset_left hNull
  have hRestrict : timeMeasure T (O ∩ Ioo 0 T) = (volume : Measure ℝ) (O ∩ Ioo 0 T) := by
    rw [timeMeasure, Measure.restrict_apply (hO.inter isOpen_Ioo).measurableSet,
      inter_eq_left.mpr (inter_subset_right.trans Ioo_subset_Ioc_self)]
  exact (ne_of_gt hPos) (hRestrict.symm.trans hSmall)

end ChaplyginBlowup.TimeSobolev
