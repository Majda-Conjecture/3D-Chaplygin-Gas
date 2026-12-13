import ChaplyginBlowup.CoherentSpatialTraceJets
import ChaplyginBlowup.AcousticJacobiTraceSum

/-! The physical base identifies all closed continuous spatial traces,
including both endpoints, when the joint representatives agree. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem spatialTraceWords_eq_of_ae_base {T : ℝ} (hT : 0 < T)
    (U V : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t))
    (h₀ : ∀ᵐ t ∂timeMeasure T, traceExtension hT.le (U []) t = traceExtension hT.le (V []) t) :
    U = V := by
  have hBase : U [] = V [] := by
    apply traceToLp_injective_of_pos hT
    apply Lp.ext
    filter_upwards [h₀,traceToLp_ae hT.le (U []),traceToLp_ae hT.le (V [])] with t ht hu hv
    exact hu.trans (ht.trans hv.symm)
  funext w
  apply ContinuousMap.ext
  intro t
  exact (hU w.length t).eq_of_base (hV w.length t)
    (congrArg (fun Q : Trace T (HilbertSpatialL2 K) => Q t) hBase) w le_rfl le_rfl

end ChaplyginBlowup.Acoustic
