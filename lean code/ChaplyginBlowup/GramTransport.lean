import ChaplyginBlowup.GramProjection
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Time derivatives of the actual Gram inverse and recovery map. -/

noncomputable section

open Set ContinuousLinearMap

namespace ChaplyginBlowup.Variational

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private def realAdjoint : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) where
  toFun U := U.adjoint
  map_add' := map_add ContinuousLinearMap.adjoint
  map_smul' c U := by simp
  cont := ContinuousLinearMap.adjoint.continuous

/-- The usual derivative of the Gram operator in the operator norm. -/
theorem gramOperator_hasDerivAt {U : ℝ → E →L[ℝ] F} {U' : E →L[ℝ] F} {t : ℝ}
    (hU : HasDerivAt U U' t) :
    HasDerivAt (fun s => gramOperator (U s)) (U'.adjoint.comp (U t) + (U t).adjoint.comp U') t := by
  have hAdj := (realAdjoint (E := E) (F := F)).hasFDerivAt.comp_hasDerivAt t hU
  exact hAdj.clm_comp hU

set_option maxHeartbeats 700000 in
/-- The actual Gram inverse has the inverse-operator derivative. -/
theorem gramInverse_hasDerivAt {U : ℝ → E →L[ℝ] F} {U' : E →L[ℝ] F} {t : ℝ}
    (hU : HasDerivAt U U' t) (hG : IsUnit (gramOperator (U t))) :
    let D := U'.adjoint.comp (U t) + (U t).adjoint.comp U'
    let F₀ := Ring.inverse (gramOperator (U t))
    HasDerivAt (fun s => Ring.inverse (gramOperator (U s))) (-(F₀ * D * F₀)) t := by
  intro D F₀
  obtain ⟨e, he⟩ := hG
  have hn := hasFDerivAt_ringInverse (𝕜 := ℝ) e
  rw [he] at hn
  have h := hn.comp_hasDerivAt t (gramOperator_hasDerivAt hU)
  change HasDerivAt (fun s => Ring.inverse (gramOperator (U s))) (-(↑e⁻¹ * D * ↑e⁻¹)) t at h
  dsimp only [F₀]
  rwa [← he, Ring.inverse_unit]

/-- Recover the image-valued velocity remainder from its momentum on the fixed
domain of the Gram operator. -/
def gramVelocityMap (U : E →L[ℝ] F) : E →L[ℝ] F :=
  U.comp (Ring.inverse (gramOperator U))

/-- Differentiate the actual recovery map in time. -/
theorem gramVelocityMap_hasDerivAt {U : ℝ → E →L[ℝ] F} {U' : E →L[ℝ] F} {t : ℝ}
    (hU : HasDerivAt U U' t) (hG : IsUnit (gramOperator (U t))) :
    let D := U'.adjoint.comp (U t) + (U t).adjoint.comp U'
    let F₀ := Ring.inverse (gramOperator (U t))
    HasDerivAt (fun s => gramVelocityMap (U s)) (U'.comp F₀ - (U t).comp (F₀ * D * F₀)) t := by
  intro D F₀
  have hi := hU.clm_comp (gramInverse_hasDerivAt hU hG)
  simpa only [gramVelocityMap, comp_neg, sub_eq_add_neg] using hi

end ChaplyginBlowup.Variational
