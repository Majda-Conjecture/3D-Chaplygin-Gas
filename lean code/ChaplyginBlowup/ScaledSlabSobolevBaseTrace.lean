import ChaplyginBlowup.ScaledSlabSobolevCoherentRestrictions

/-! Forgetting the derivative coordinates is an injective continuous
linear map of the actual source or correction into its physical trace. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option synthInstance.maxHeartbeats 450000 in
def scaledSlabSobolevBaseTrace {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq) (q m : ℕ) :
    scaledSlabSobolevGraph E hT hf q m →L[ℝ] Trace T (HilbertSpatialL2 E) := by
  let H (i : Fin (q+1)) := scaledSpatialJetGraph (K := E) freq (m-i.val)
  let A : H 0 →L[ℝ] HilbertSpatialL2 E :=
    (spatialJetRead freq m ⟨0,Fin.elim0⟩).comp (scaledSpatialJetGraph (K := E) freq m).subtypeL
  let Q : (∀ i : Fin (q+1), Trace T (H i)) →L[ℝ] Trace T (H 0) := ContinuousLinearMap.proj 0
  exact (A.compLeftContinuous ℝ (Icc (0:ℝ) T)).comp (Q.comp (scaledSlabSobolevGraph E hT hf q m).subtypeL)

omit [CompleteSpace E] in
set_option maxHeartbeats 3500000 in
theorem scaledSlabSobolevBaseTrace_apply {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q m : ℕ) (U : scaledSlabSobolevGraph E hT hf q m) (t : Icc (0:ℝ) T) :
    scaledSlabSobolevBaseTrace (E := E) hT hf q m U t =
      scaledSlabSobolevValue (K := E) hT hf q m t U := rfl

set_option maxHeartbeats 3500000 in
theorem scaledSlabSobolevBaseTrace_injective {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (q m : ℕ) :
    Function.Injective (scaledSlabSobolevBaseTrace (E := E) hT.le hf q m) := by
  intro U V h
  apply scaledSlabSobolevValue_injective hT hf q m U V
  intro t
  exact congrArg (fun W : Trace T (HilbertSpatialL2 E) => W t) h

set_option maxHeartbeats 3500000 in
theorem scaledSlabSobolevBaseTrace_lower {T freq : ℝ} (hT : 0 ≤ T) (hf : 0 < freq)
    (q : ℕ) {m n : ℕ} (hmn : m ≤ n) (U : scaledSlabSobolevGraph E hT hf q n) :
    scaledSlabSobolevBaseTrace (E := E) hT hf q m (lowerScaledSlabSobolevGraph (E := E) hT hf q hmn U) =
      scaledSlabSobolevBaseTrace (E := E) hT hf q n U := by
  apply ContinuousMap.ext
  intro t
  exact scaledSlabSobolevValue_lower hT hf q hmn U t

end ChaplyginBlowup.Acoustic
