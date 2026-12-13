import ChaplyginBlowup.LinearEvolutionOfContinuousGenerator
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData

/-! Construct the genuine evolution for the original normalized coefficient
and the normalized physical source on one closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 3200000 in
theorem exists_transverseEvolution_of_frameTraces
    {T Kf : ℝ} (hT : 0 ≤ T) (hKf : 0 < Kf)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (f : Trace T F)
    (hFiber : ∀ (t : Icc (0:ℝ) T) z, ‖z‖ ≤ Kf*‖Q t z‖) :
    ∃ (B : Trace T (E →L[ℝ] E)) (g : Trace T E) (U : Evolution T hT B),
      U.forward (leftEndpoint hT) = ContinuousLinearMap.id ℝ E ∧
      ‖B‖ ≤ 2*Kf*‖Q₁‖ ∧ ‖g‖ ≤ Kf*‖f‖ ∧
      ∀ t : Icc (0:ℝ) T,
        let P := (Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint
        B t = -(2:ℝ) • P.comp (Q₁ t) ∧ g t = P (f t) := by
  let q : ℝ → Trace T (E →L[ℝ] F) := fun _ => Q
  let q₁ : ℝ → Trace T (E →L[ℝ] F) := fun _ => Q₁
  let p : ℝ → Trace T F := fun _ => f
  have hq : ContDiffOn ℝ 0 q univ := contDiffOn_const
  have hq₁ : ContDiffOn ℝ 0 q₁ univ := contDiffOn_const
  have hp : ContDiffOn ℝ 0 p univ := contDiffOn_const
  obtain ⟨B,g,_,_,hData⟩ := exists_transverseHistory_normalizedTraceData
    (D := ℝ) (E := E) (F := F) hKf q q₁ p hq hq₁ hp (fun _ _ => hFiber)
  obtain ⟨U,hU⟩ := Evolution.exists_of_continuousGenerator hT (B 0)
  exact ⟨B 0,g 0,U,hU,hData 0 (mem_univ _)⟩

end ChaplyginBlowup.Ray
