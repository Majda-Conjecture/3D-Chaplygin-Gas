import ChaplyginBlowup.AcousticFiniteSlabSolution
import ChaplyginBlowup.AcousticFiniteProjectedFeedbackIdentity
import ChaplyginBlowup.SymmetricSlabFeedbackIdentity
import ChaplyginBlowup.SymmetricSlabWeakEnergy

/-! Uniqueness of the full-slab finite trajectory for the actual pressure
feedback at energy order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem onTimeSubinterval_full {T : ℝ} (S : SymmetricSlabCoefficients T AcousticFibre) :
    S.onTimeSubinterval (a := 0) (d := T) le_rfl (by rw [zero_add]) = S := by
  cases S
  simp only [SymmetricSlabCoefficients.onTimeSubinterval,zero_add]

set_option maxHeartbeats 10000000 in
/-- A weak energy trajectory for the same physical forcing and bounded
mass feedback agrees at every time with the finite short-step solution. -/
theorem FiniteAcousticSlabSolution.eq_trace_of_weighted_weakEvolution
    {T a R : ℝ} (hT : 0 < T) {m : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {S : SymmetricSlabCoefficients T AcousticFibre} {E : List Space → TimeL2 T EnergySpace}
    (U : FiniteAcousticSlabSolution S m a R c v E 0 (b := 0) le_rfl hT (by rw [zero_add]))
    (hc : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (hK : ∀ t, MemLp (fun x => weightedSymmetricAcousticFeedback a R c v (t,x)) ∞ (volume : Measure Space))
    (hKc : ContinuousOn (fun t => spatialCoefficientL2 (hK t)) (Icc 0 T))
    (L : ℝ → EnergySpace →L[ℝ] EnergySpace) (hL : ContinuousOn L (Icc 0 T))
    (hProjection : ∀ f, acousticProjectedSource U.projection f =
      boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) f)
    (W : Trace T EnergySpace) :
    let _H := fun t => (L t).comp (spatialCoefficientL2 (hK t))
    let hH := hL.clm_comp hKc
    S.IsWeakEvolution ⊤ 0
      (boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) (E [])+
        boundedL2Multiplier (memLp_top_of_timeContinuousOn hH) (traceToLp hT.le W))
      (traceToLp hT.le W) →
    U.spatialTrace [] = W := by
  intro H hH hWeak
  let V : Trace T EnergySpace := U.spatialTrace []
  let F := boundedL2Multiplier (memLp_top_of_timeContinuousOn hL) (E [])
  let y := traceToLp hT.le V
  have hRaw : U.rawExternal [] = E [] := by
    apply Lp.ext
    simpa only [zero_add] using U.rawExternal_restriction []
  have hExternal : U.external [] = F := by
    exact (U.external_projected.trans (congrArg (acousticProjectedSource U.projection) hRaw)).trans
      (hProjection (E []))
  have hFeedback : U.feedback [] = boundedL2Multiplier (memLp_top_of_timeContinuousOn hH) y :=
    U.feedback_actual.eq_multiplier_on_fullSlab hc hK hKc L hL hProjection
  have hData : (U.external+U.feedback) [] = F+boundedL2Multiplier (memLp_top_of_timeContinuousOn hH) y :=
    congrArg₂ (·+·) hExternal hFeedback
  have hV : S.IsWeakEvolution ⊤ 0 (F+boundedL2Multiplier (memLp_top_of_timeContinuousOn hH) y) y := by
    have h := U.evolution
    rw [onTimeSubinterval_full S, hData] at h
    exact h
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  have hBound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖H t‖ ≤ max M 0 :=
    (hM t ht).trans (le_max_left _ _)
  have h₁ := SymmetricSlabCoefficients.IsWeakEvolution.source_as_feedback
    S ⊤ H hH (le_max_right M 0) hBound hV
  have h₂ := SymmetricSlabCoefficients.IsWeakEvolution.source_as_feedback
    S ⊤ H hH (le_max_right M 0) hBound hWeak
  exact SymmetricSlabCoefficients.IsWeakEvolution.trace_eq_of_same_data hT
    (fun _ _ => by simp only [Submodule.starProjection_top,id_apply]) h₁ h₂

end ChaplyginBlowup.Acoustic
