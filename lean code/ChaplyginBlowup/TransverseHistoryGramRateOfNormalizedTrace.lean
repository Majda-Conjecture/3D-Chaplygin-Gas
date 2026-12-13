import ChaplyginBlowup.TransverseHistoryNormalizedClosedTrace

/-! Multiplication by the actual Gram matrix converts the normalized
closed rate back to the original skew equation. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 12000000 in
theorem transverseHistory_gramRate_of_normalizedTrace
    {T : ℝ} (hT : 0 ≤ T)
    (Q Q₁ : Trace T (E →L[ℝ] F)) (A : Trace T (E →L[ℝ] E)) (g W : Trace T E)
    (t : Icc (0:ℝ) T) (hUnit : IsUnit (gramOperator (Q t)))
    (hQ : HasDerivWithinAt (traceExtension hT Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hA : A t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint).comp (Q₁ t))
    (hW : HasDerivWithinAt (traceExtension hT W) (A t (W t)+g t) (Icc 0 T) (t:ℝ)) :
    HasDerivWithinAt (fun s => gramOperator (traceExtension hT Q s) (traceExtension hT W s))
      (gramOperator (Q t) (g t)+historySkew (Q t) (Q₁ t) (W t)) (Icc 0 T) (t:ℝ) := by
  let q := traceExtension hT Q
  let w := traceExtension hT W
  have hqt : q t = Q t := by
    change Q (projIcc 0 T hT t) = Q t
    rw [projIcc_of_mem hT t.property]
  have hwt : w t = W t := by
    change W (projIcc 0 T hT t) = W t
    rw [projIcc_of_mem hT t.property]
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hQa := adj.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hQ
  have hG := hQa.clm_comp hQ
  change HasDerivWithinAt (fun s => gramOperator (q s))
    ((Q₁ t).adjoint.comp (q t)+(q t).adjoint.comp (Q₁ t)) (Icc 0 T) (t:ℝ) at hG
  rw [hqt] at hG
  have hd := hG.clm_apply hW
  change HasDerivWithinAt _ (((Q₁ t).adjoint.comp (Q t)+(Q t).adjoint.comp (Q₁ t)) (w t)+
    gramOperator (q t) (A t (W t)+g t)) (Icc 0 T) (t:ℝ) at hd
  rw [hwt,hqt,hA] at hd
  let N := Ring.inverse (gramOperator (Q t))
  have hN (u : E) : gramOperator (Q t) (N u) = u :=
    congrArg (fun B : E →L[ℝ] E => B u) (Ring.mul_inverse_cancel _ hUnit)
  apply hd.congr_deriv
  change ((Q₁ t).adjoint.comp (Q t)+(Q t).adjoint.comp (Q₁ t)) (W t)+
      (gramOperator (Q t)) ((-(2:ℝ)) • N ((Q t).adjoint (Q₁ t (W t)))+g t) =
    (gramOperator (Q t)) (g t)+historySkew (Q t) (Q₁ t) (W t)
  simp only [historySkew,add_apply,sub_apply,comp_apply,map_add,map_smul,hN]
  module

end ChaplyginBlowup.Ray
