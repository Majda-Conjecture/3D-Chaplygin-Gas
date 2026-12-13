import ChaplyginBlowup.TransverseForcedHistoryGramDerivative
import ChaplyginBlowup.GramTransport
import ChaplyginBlowup.RayHistoryPulledMomentum
import Mathlib.Tactic.Module

/-! The continuous historical representative satisfies the original
transverse ODE with the actual inverse Gram matrix. Here the existing
`historySkew` is the negative of the skew matrix in the manuscript. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 8000000 in
theorem transverseForcedHistory_normalizedDerivative
    {T : ℝ} (hT : 0 ≤ T) (Q Q₁ : ℝ → E →L[ℝ] F)
    (hQ : ∀ (t : Icc (0:ℝ) T), HasDerivAt Q (Q₁ t) t)
    (hUnit : ∀ (t : Icc (0:ℝ) T), IsUnit (gramOperator (Q t)))
    (W : Trace T E) (f : E) (t : Icc (0:ℝ) T)
    (hGram : HasDerivWithinAt
      (fun s => gramOperator (Q (projIcc 0 T hT s)) (traceExtension hT W s))
      (f+historySkew (Q t) (Q₁ t) (W t)) (Icc 0 T) t) :
    let N := Ring.inverse (gramOperator (Q t))
    HasDerivWithinAt (traceExtension hT W)
      (N f-(2:ℝ) • N ((Q t).adjoint (Q₁ t (W t)))) (Icc 0 T) t := by
  intro N
  let G := gramOperator (Q t)
  let D := (Q₁ t).adjoint.comp (Q t)+(Q t).adjoint.comp (Q₁ t)
  let w := W t
  have hi : N (G w) = w := by
    have he := Ring.inverse_mul_cancel G (hUnit t)
    exact congrArg (fun L : E →L[ℝ] E => L w) he
  have hD := (gramInverse_hasDerivAt (hQ t) (hUnit t)).hasDerivWithinAt.clm_apply hGram
  change HasDerivWithinAt
    (fun s => Ring.inverse (gramOperator (Q s))
      (gramOperator (Q (projIcc 0 T hT s)) (traceExtension hT W s)))
    ((-(N*D*N)) (gramOperator (Q (projIcc 0 T hT t)) (traceExtension hT W t))+
      N (f+historySkew (Q t) (Q₁ t) w)) (Icc 0 T) t at hD
  have hWt : traceExtension hT W t = w := by
    change W (projIcc 0 T hT t) = W t
    rw [projIcc_of_mem hT t.property]
  rw [projIcc_of_mem hT t.property,hWt] at hD
  have hDeriv : (-(N*D*N)) (G w)+N (f+historySkew (Q t) (Q₁ t) w) =
      N f-(2:ℝ) • N ((Q t).adjoint (Q₁ t w)) := by
    change -(N (D (N (G w))))+N (f+historySkew (Q t) (Q₁ t) w) = _
    rw [hi]
    simp only [D,historySkew,add_apply,sub_apply,comp_apply,map_add,map_sub]
    module
  rw [hDeriv] at hD
  have hEq (s : ℝ) (hs : s ∈ Icc 0 T) :
      traceExtension hT W s =
        Ring.inverse (gramOperator (Q s))
          (gramOperator (Q (projIcc 0 T hT s)) (traceExtension hT W s)) := by
    rw [projIcc_of_mem hT hs]
    have h := Ring.inverse_mul_cancel (gramOperator (Q s)) (hUnit ⟨s,hs⟩)
    exact (congrArg (fun L : E →L[ℝ] E => L (traceExtension hT W s)) h).symm
  exact hD.congr hEq (hEq t t.property)

end ChaplyginBlowup.Ray
