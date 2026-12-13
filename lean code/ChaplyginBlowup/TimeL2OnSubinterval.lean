import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! Restriction of the original time L² source to a translated physical
subinterval, preserving its actual spatial derivatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.TimeSobolev

/-- Translation sends the local time measure precisely to the original subinterval. -/
theorem measurePreserving_timeMeasure_add (b d : ℝ) :
    MeasurePreserving (fun s : ℝ => b+s) (timeMeasure d) ((volume : Measure ℝ).restrict (Ioc b (b+d))) := by
  have h := measurePreserving_add_left (volume : Measure ℝ) b
  refine ⟨h.measurable,?_⟩
  have hpre : (fun s : ℝ => b+s) ⁻¹' Ioc b (b+d) = Ioc 0 d := by
    ext s
    change (b < b+s ∧ b+s ≤ b+d) ↔ (0 < s ∧ s ≤ d)
    constructor <;> intro hs <;> constructor <;> linarith [hs.1,hs.2]
  rw [timeMeasure,← hpre,← (measurableEmbedding_addLeft b).restrict_map (volume : Measure ℝ),h.map_eq]

/-- Every word of the actual finite source can be restricted to the same
translated time interval, with its original almost-everywhere representative. -/
theorem exists_timeL2_spatialJets_onSubinterval
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T b d : ℝ} (hb : 0 ≤ b) (hbd : b+d ≤ T) {m : ℕ}
    (F : List Space → TimeL2 T (HilbertSpatialL2 E)) (hF : HasTimeL2SpatialWeakDerivativesTo m F) :
    ∃ U : List Space → TimeL2 d (HilbertSpatialL2 E),
      HasTimeL2SpatialWeakDerivativesTo m U ∧
      ∀ l, (U l : ℝ → HilbertSpatialL2 E) =ᵐ[timeMeasure d] fun s => F l (b+s) := by
  let ν := (volume : Measure ℝ).restrict (Ioc b (b+d))
  have hLe : ν ≤ timeMeasure T := by
    apply Measure.restrict_mono
    · exact fun s hs => ⟨hb.trans_lt hs.1,hs.2.trans hbd⟩
    · exact le_rfl
  have hShift := measurePreserving_timeMeasure_add b d
  have hMem (l : List Space) : MemLp (fun s => F l (b+s)) 2 (timeMeasure d) :=
    ((Lp.memLp (F l)).mono_measure hLe).comp_measurePreserving hShift
  let U (l : List Space) := (hMem l).toLp (fun s => F l (b+s))
  have hU (l : List Space) : (U l : ℝ → HilbertSpatialL2 E) =ᵐ[timeMeasure d] fun s => F l (b+s) :=
    (hMem l).coeFn_toLp
  refine ⟨U,?_,hU⟩
  intro l e hl
  have hDer := hShift.quasiMeasurePreserving.ae (ae_mono hLe (hF l e hl))
  filter_upwards [hU l,hU (e::l),hDer] with s hs ht hu
  rw [hs,ht]
  exact hu

end ChaplyginBlowup.TimeSobolev
