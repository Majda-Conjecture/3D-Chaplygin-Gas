import ChaplyginBlowup.GramTransport

/-! One-sided derivatives of the actual Gram matrix and its inverse
on a closed time interval. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Variational

theorem hasDerivWithinAt_ringInverse_of_isUnit {R : Type*} [NormedRing R]
    [NormedAlgebra ℝ R] [CompleteSpace R] {M : ℝ → R} {dM : R} {I : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M dM I t) (hUnit : IsUnit (M t)) :
    let N := Ring.inverse (M t)
    HasDerivWithinAt (fun s => Ring.inverse (M s)) (-(N*dM*N)) I t := by
  intro N
  obtain ⟨u,hu⟩ := hUnit
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h
  have hInv := h.comp_hasDerivWithinAt t hM
  change HasDerivWithinAt (fun s => Ring.inverse (M s)) (-(↑u⁻¹*dM*↑u⁻¹)) I t at hInv
  dsimp only [N]
  rwa [← hu,Ring.inverse_unit]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem gramOperator_hasDerivWithinAt {Q : ℝ → E →L[ℝ] F} {dQ : E →L[ℝ] F} {I : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q dQ I t) :
    HasDerivWithinAt (fun s => gramOperator (Q s)) (dQ.adjoint.comp (Q t)+(Q t).adjoint.comp dQ) I t := by
  let adj : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hAdj := adj.hasFDerivAt.comp_hasDerivWithinAt t hQ
  exact hAdj.clm_comp hQ

theorem gramInverse_hasDerivWithinAt {Q : ℝ → E →L[ℝ] F} {dQ : E →L[ℝ] F} {I : Set ℝ} {t : ℝ}
    (hQ : HasDerivWithinAt Q dQ I t) (hUnit : IsUnit (gramOperator (Q t))) :
    let N := Ring.inverse (gramOperator (Q t))
    HasDerivWithinAt (fun s => Ring.inverse (gramOperator (Q s)))
      (-(N*(dQ.adjoint.comp (Q t)+(Q t).adjoint.comp dQ)*N)) I t :=
  hasDerivWithinAt_ringInverse_of_isUnit (gramOperator_hasDerivWithinAt hQ) hUnit

end ChaplyginBlowup.Variational
