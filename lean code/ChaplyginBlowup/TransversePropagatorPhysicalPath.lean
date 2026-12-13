import ChaplyginBlowup.LinearEvolutionPropagatorTrace
import ChaplyginBlowup.TransverseNormalizedHomogeneousPath

/-! Every column of the normalized evolution is a tangent trajectory
of the original geometric equation on the forward interval. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational EulerLinearDuhamel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 2800000 in
theorem transversePropagator_physicalPath
    {T : ℝ} {hT : 0 ≤ T} {J : Set ℝ} (hJ : J ⊆ Icc 0 T)
    (Q : ℝ → E →L[ℝ] Space) (A : ℝ → Space →L[ℝ] Space) (m : ℝ → Space)
    {B : Trace T (E →L[ℝ] E)} (U : Evolution T hT B)
    (hQ : ∀ r ∈ J, HasDerivWithinAt Q ((A r).comp (Q r)) J r)
    (hm : ∀ r ∈ J, m r ≠ 0)
    (hRange : ∀ r ∈ J, Set.range (Q r) = {x : Space | ⟪m r,x⟫ = 0})
    (hUnit : ∀ r ∈ J, IsUnit (gramOperator (Q r)))
    (hB : ∀ r (hr : r ∈ J) z, B ⟨r,hJ hr⟩ z = -(2:ℝ) •
      Ring.inverse (gramOperator (Q r)) ((Q r).adjoint (A r (Q r z))))
    (s : Icc (0:ℝ) T) (z : E) :
    let w := traceExtension hT (U.propagatorTrace s z)
    let u (r : ℝ) := Q r (w r)
    ∀ r ∈ J, ⟪m r,u r⟫ = 0 ∧ HasDerivWithinAt u (amplitudeRhs (A r) (m r) (u r)) J r := by
  intro w u r hr
  let r₀ : Icc (0:ℝ) T := ⟨r,hJ hr⟩
  have hw := (U.propagatorTrace_hasDerivWithinAt s r₀ z).mono hJ
  have hEval : U.propagatorTrace s z r₀ = w r := by
    change U.propagatorTrace s z r₀ = U.propagatorTrace s z (projIcc 0 T hT r)
    rw [projIcc_of_mem hT (hJ hr)]
  change HasDerivWithinAt w (B r₀ (U.propagatorTrace s z r₀)) J r at hw
  rw [hEval,hB r hr] at hw
  exact normalizedHomogeneousPath_hasDerivWithinAt Q (A r) (m r) w
    (hQ r hr) (hm r hr) (hRange r hr) (hUnit r hr) hw

end ChaplyginBlowup.Ray
