import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.OpenAIGeometry.SeparatingTimeDerivative

/-! Apply the separating-observation argument to compact spatial tests.
Time derivatives of all weak spatial jets are obtained from the
same continuous physical trajectory and its continuous equation. -/

noncomputable section

open Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 3200000 in
theorem hasDerivWithinAt_spatialWeakTraces {T : ℝ} (hT : 0 ≤ T) {D : Type*}
    (e : D → Space) (U V : List D → Trace T L²)
    (hU : ∀ t l i, IsSpatialWeakDerivative (e i) (U l t) (U (i::l) t))
    (hV : ∀ t l i, IsSpatialWeakDerivative (e i) (V l t) (V (i::l) t))
    (h₀ : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (U [])) (V [] t) (Icc 0 T) t) :
    ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U l)) (V l t) (Icc 0 T) t := by
  let L (ψ : SpatialTest K) : L² →L[ℝ] ℝ := (innerSL ℝ (E := L²)).flip (spatialTestL2 ψ)
  have hSep : Function.Injective (fun u : L² => fun ψ : SpatialTest K => L ψ u) := by
    intro u v hu
    apply ext_inner_right ℝ
    intro w
    refine (denseRange_spatialTestL2 (K := K)).induction_on w
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    exact fun ψ => congrFun hu ψ
  intro l
  induction l with
  | nil => exact h₀
  | cons i l ih =>
    apply hasDerivWithinAt_trace_of_separating_observations hT (U (i::l)) (V (i::l)) L hSep
    intro ψ t ht
    let φ : SpatialTest K := TestFunction.lineDerivCLM ℝ (e i) ψ
    let s : Icc (0:ℝ) T := ⟨t,ht.1.le,ht.2.le⟩
    have hU' : (fun r => L ψ (traceExtension hT (U (i::l)) r)) =
        fun r => -(L φ (traceExtension hT (U l) r)) :=
      funext fun r => hU (projIcc 0 T hT r) l i ψ
    have hD : HasDerivAt (traceExtension hT (U l)) (V l s) t :=
      (ih s).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [hU']
    apply ((L φ).hasFDerivAt.comp_hasDerivAt t hD).neg.congr_deriv
    exact (hV s l i ψ).symm

end ChaplyginBlowup.TimeSobolev
