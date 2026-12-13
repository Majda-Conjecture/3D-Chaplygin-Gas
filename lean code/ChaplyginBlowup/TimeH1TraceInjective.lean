import ChaplyginBlowup.TimeSobolevCalculus

/-! A genuine H¹ graph is determined by its full continuous trace. -/

noncomputable section
open MeasureTheory
namespace ChaplyginBlowup.TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem H1_eq_of_trace_eq {T : ℝ} (hT : 0 < T) (u v : H1 (E := E) T)
    (h : trace hT u = trace hT v) : u = v := by
  have hfst : (u : Graph T E).fst = (v : Graph T E).fst := by
    rw [← trace_toLp hT u,← trace_toLp hT v,h]
  have hsnd : (u : Graph T E).snd = (v : Graph T E).snd := by
    apply Lp.ext
    filter_upwards [traceExtension_hasDerivAt_ae hT u,traceExtension_hasDerivAt_ae hT v] with t hu hv
    rw [h] at hu
    exact hu.unique hv
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst hsnd

end ChaplyginBlowup.TimeSobolev
