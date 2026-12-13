import ChaplyginBlowup.TransverseNormalizedHomogeneousPath

/-! Recover the homogeneous frame equation from the same actual
transverse amplitude. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 5500000 in
/-- The coordinates of a given physical amplitude obey the same Gram
generator that transports that amplitude in the forward construction. -/
theorem normalizedHomogeneousCoordinates_hasDerivWithinAt
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t)
    (Q : ℝ → E →L[ℝ] Space) (A : Space →L[ℝ] Space) (m : Space)
    (u : ℝ → Space) (w : ℝ → E) (d : E)
    (hQ : HasDerivWithinAt Q (A.comp (Q t)) S t)
    (hm : m ≠ 0) (hRange : Set.range (Q t) = {x : Space | ⟪m,x⟫ = 0})
    (hUnit : IsUnit (gramOperator (Q t)))
    (hRead : EqOn u (fun s => Q s (w s)) S)
    (hU : HasDerivWithinAt u (amplitudeRhs A m (u t)) S t)
    (hW : HasDerivWithinAt w d S t) :
    HasDerivWithinAt w (-(2:ℝ) • Ring.inverse (gramOperator (Q t)) ((Q t).adjoint (A (u t)))) S t := by
  let d₀ := -(2:ℝ) • Ring.inverse (gramOperator (Q t)) ((Q t).adjoint (A (u t)))
  have hPhys : HasDerivWithinAt u (A (u t)+Q t d) S t := by
    have h := (hQ.clm_apply hW).congr (fun r hr => hRead hr) (hRead ht)
    have hValue : u t = Q t (w t) := hRead ht
    exact h.congr_deriv (congrArg (fun x => A x+Q t d) hValue.symm)
  have hRate : A (u t)+Q t d = amplitudeRhs A m (u t) :=
    (hPhys.derivWithin hS).symm.trans (hU.derivWithin hS)
  have hExact : A (u t)+Q t d₀ = amplitudeRhs A m (u t) := by
    dsimp only [d₀]
    rw [map_smul,← gramProjection_apply,gramProjection_eq_sub_normal (Q t) hUnit m hm hRange]
    dsimp only [amplitudeRhs]
    simp only [smul_sub,smul_smul,mul_div_assoc]
    module
  have hLeft : Function.LeftInverse (fun x => Ring.inverse (gramOperator (Q t)) ((Q t).adjoint x)) (Q t) := by
    intro x
    exact congrArg (fun R : E →L[ℝ] E => R x) (Ring.inverse_mul_cancel (gramOperator (Q t)) hUnit)
  have hEq : d = d₀ := hLeft.injective (add_left_cancel (hRate.trans hExact.symm))
  exact hW.congr_deriv hEq

end ChaplyginBlowup.Ray
