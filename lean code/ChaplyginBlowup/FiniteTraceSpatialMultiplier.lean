import ChaplyginBlowup.AcousticFiniteMultiplierTrace
import ChaplyginBlowup.AcousticJacobiBesselTraceJets

/-! Apply a time-continuous finite spatial multiplier to a Sobolev
trace. Every computed derivative stays within the available order. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10000000 in
theorem exists_finite_trace_spatialJets_of_continuousMultiplier {T : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (A : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (hAcont : HasContinuousBoundedSpatialDerivativesTo n A)
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    ∃ V : List Space → Trace T (HilbertSpatialL2 E),
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t, ∀ᵐ x ∂(volume : Measure Space), V [] t x = A t x (U [] t x)) := by
  obtain ⟨M,hM,hDiff⟩ := exists_finite_spatialMultiplierTrace A hA hAcont
  let V (l : List Space) : Trace T (HilbertSpatialL2 E) :=
    ⟨fun t => spatialWeakOrderedProduct (fun j => M j t) (fun j => U j t) l,
      continuous_spatialWeakOrderedProduct M U l⟩
  refine ⟨V,?_,?_⟩
  · intro t l e hl
    change IsSpatialWeakDerivative e
      (orderedJetProduct (fun j => M j t) (fun j => U j t) l)
      (orderedJetProduct (fun j => M j t) (fun j => U j t) (e::l))
    apply orderedJetProduct_weakDerivative (fun j => M j t) (fun j => U j t) l e e
    intro p hp
    rw [add_comm]
    have hLen := derivativePartitions_length hp
    exact hDiff p.1 e (by omega) t (hU t p.2 e (by omega))
  · intro t
    change ∀ᵐ x ∂volume, spatialWeakOrderedProduct (fun j => M j t) (fun j => U j t) [] x = _
    rw [spatialWeakOrderedProduct_nil]
    exact hM [] (Nat.zero_le n) t (U [] t)

end ChaplyginBlowup.Acoustic
