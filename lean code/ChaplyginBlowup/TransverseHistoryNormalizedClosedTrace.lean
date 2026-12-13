import ChaplyginBlowup.TransverseForcedHistoryNormalizedDerivative

/-! Recover the normalized equation on the closed interval directly from
the Gram readout and the within-interval derivative of the transported frame. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Ray

open TimeSobolev Variational

variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 11000000 in
theorem transverseHistory_normalizedDerivative_of_closedTrace
    {T : ℝ} (hT : 0 ≤ T) (Q Q₁ : Trace T (E →L[ℝ] F)) (W : Trace T E)
    (hUnit : ∀ t, IsUnit (gramOperator (Q t))) (t : Icc (0:ℝ) T) (f : E)
    (hQ : HasDerivWithinAt (traceExtension hT Q) (Q₁ t) (Icc 0 T) (t:ℝ))
    (hGram : HasDerivWithinAt
      (fun s => gramOperator (traceExtension hT Q s) (traceExtension hT W s))
      (f+historySkew (Q t) (Q₁ t) (W t)) (Icc 0 T) (t:ℝ)) :
    let N := Ring.inverse (gramOperator (Q t))
    HasDerivWithinAt (traceExtension hT W)
      (N f-(2:ℝ) • N ((Q t).adjoint (Q₁ t (W t)))) (Icc 0 T) (t:ℝ) := by
  intro N
  let q := traceExtension hT Q
  let w := traceExtension hT W
  let G := gramOperator (Q t)
  let D := (Q₁ t).adjoint.comp (Q t)+(Q t).adjoint.comp (Q₁ t)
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
  have hN : HasDerivWithinAt (fun s => Ring.inverse (gramOperator (q s)))
      (-(N*D*N)) (Icc 0 T) (t:ℝ) := by
    obtain ⟨u,hu⟩ := hUnit t
    have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) (R := E →L[ℝ] E) u
    rw [hu,← congrArg gramOperator hqt] at hi
    have hd := hi.comp_hasDerivWithinAt (t:ℝ) hG
    change HasDerivWithinAt (fun s => Ring.inverse (gramOperator (q s)))
      (-(↑u⁻¹ * D * ↑u⁻¹)) (Icc 0 T) (t:ℝ) at hd
    change HasDerivWithinAt _
      (-(Ring.inverse (gramOperator (Q t))*D*Ring.inverse (gramOperator (Q t)))) _ _
    rw [← hu,Ring.inverse_unit]
    exact hd
  have hd := hN.clm_apply hGram
  change HasDerivWithinAt
    (fun s => Ring.inverse (gramOperator (q s)) (gramOperator (q s) (w s)))
    ((-(N*D*N)) (gramOperator (q t) (w t))+
      (Ring.inverse (gramOperator (q t))) (f+historySkew (Q t) (Q₁ t) (W t)))
    (Icc 0 T) (t:ℝ) at hd
  rw [hqt,hwt] at hd
  have hGN (s : ℝ) (z : E) :
      Ring.inverse (gramOperator (q s)) (gramOperator (q s) z) = z :=
    congrArg (fun B : E →L[ℝ] E => B z)
      (Ring.inverse_mul_cancel _ (hUnit (projIcc 0 T hT s)))
  have hDeriv : (-(N*D*N)) (G (W t))+N (f+historySkew (Q t) (Q₁ t) (W t)) =
      N f-(2:ℝ) • N ((Q t).adjoint (Q₁ t (W t))) := by
    have h₁ : N (G (W t)) = W t :=
      congrArg (fun B : E →L[ℝ] E => B (W t)) (Ring.inverse_mul_cancel _ (hUnit t))
    change -(N (D (N (G (W t)))))+N (f+historySkew (Q t) (Q₁ t) (W t)) = _
    rw [h₁]
    simp only [D,historySkew,add_apply,sub_apply,comp_apply,map_add,map_sub]
    module
  change HasDerivWithinAt _ ((-(N*D*N)) (G (W t))+N (f+historySkew (Q t) (Q₁ t) (W t)))
    (Icc 0 T) (t:ℝ) at hd
  rw [hDeriv] at hd
  exact hd.congr_of_mem (fun s _ => (hGN s (w s)).symm) t.property

end ChaplyginBlowup.Ray
