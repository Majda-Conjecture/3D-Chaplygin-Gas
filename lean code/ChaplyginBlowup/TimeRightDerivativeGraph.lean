import ChaplyginBlowup.TimeBackwardIntegral

/-! Continuous paths with an integrable right derivative have the actual
time Sobolev graph. This includes the corner of the short history cutoff. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.TimeSobolev

/-- Right derivatives suffice; the derivative need not be continuous at a
cutoff corner. The graph keeps the given path and derivative representatives. -/
theorem exists_H1Graph_of_right_derivative {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u du : ℝ → E} (hu : ContinuousOn u (Icc 0 T)) (hu₀ : u 0 = 0)
    (hd : MemLp du 2 (timeMeasure T))
    (hdu : ∀ t ∈ Ioo 0 T, HasDerivWithinAt u (du t) (Ioi t) t) :
    ∃ w : H1 (E := E) T,
      (∀ t : Icc (0 : ℝ) T, trace hT w t = u t) ∧
      ((w : Graph T E).snd : ℝ → E) =ᵐ[timeMeasure T] du := by
  let D := hd.toLp du
  let w : H1 (E := E) T := ⟨primitiveGraph hT.le D, primitiveGraph_mem_H1 hT D⟩
  refine ⟨w, ?_, hd.coeFn_toLp⟩
  intro t
  change trace hT (⟨primitiveGraph hT.le D, primitiveGraph_mem_H1 hT D⟩ : H1 T) t = _
  rw [trace_primitiveGraph, primitiveTrace_apply]
  have hν : (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ)) ≤ timeMeasure T :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl t.property.2) le_rfl
  have hInt : IntervalIntegrable du volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).mpr
      ((hd.mono_measure hν).integrable (by norm_num))
  rw [intervalIntegral.integral_of_le t.property.1,
    integral_congr_ae (ae_mono hν hd.coeFn_toLp),
    ← intervalIntegral.integral_of_le t.property.1]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    t.property.1 (hu.mono (Icc_subset_Icc_right t.property.2))
    (fun s hs => hdu s ⟨hs.1, hs.2.trans_le t.property.2⟩) hInt
  simpa only [hu₀, sub_zero] using hFTC

end ChaplyginBlowup.TimeSobolev
