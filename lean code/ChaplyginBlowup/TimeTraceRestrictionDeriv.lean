import ChaplyginBlowup.TimeTraceRestriction

/-! Frame and curvature rates restrict to their genuine historical time
interval, with both closed endpoints interpreted as within derivatives. -/

noncomputable section

open Set
namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem traceExtension_restrictTrace_eqOn {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (Q : Trace T E) :
    EqOn (traceExtension hS (restrictTrace hST Q)) (traceExtension (hS.trans hST) Q) (Icc 0 S) := by
  intro t ht
  unfold traceExtension
  rw [projIcc_of_mem hS ht, projIcc_of_mem (hS.trans hST) (Icc_subset_Icc_right hST ht)]
  rfl

theorem hasDerivWithinAt_restrictTrace {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (Q : Trace T E)
    {v : E} {t : ℝ} (ht : t ∈ Icc 0 S)
    (hQ : HasDerivWithinAt (traceExtension (hS.trans hST) Q) v (Icc 0 T) t) :
    HasDerivWithinAt (traceExtension hS (restrictTrace hST Q)) v (Icc 0 S) t := by
  have he := traceExtension_restrictTrace_eqOn hS hST Q
  exact (hQ.mono (Icc_subset_Icc_right hST)).congr he (he ht)

theorem hasDerivAt_restrictTrace_interior {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) (Q : Trace T E)
    {v : E} {t : ℝ} (ht : t ∈ Ioo 0 S)
    (hQ : HasDerivAt (traceExtension (hS.trans hST) Q) v t) :
    HasDerivAt (traceExtension hS (restrictTrace hST Q)) v t :=
  (hasDerivWithinAt_restrictTrace hS hST Q (Ioo_subset_Icc_self ht) hQ.hasDerivWithinAt).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

end ChaplyginBlowup.TimeSobolev
