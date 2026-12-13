import ChaplyginBlowup.GramProjectionOrthogonalNormal
import ChaplyginBlowup.Ray
import Mathlib.Tactic.Module

/-! Transporting a homogeneous normalized frame path gives the original
geometric amplitude equation, including at the closed-time endpoints. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1800000 in
theorem normalizedHomogeneousPath_hasDerivWithinAt
    {S : Set ℝ} {t : ℝ} (Q : ℝ → E →L[ℝ] Space) (A : Space →L[ℝ] Space)
    (m : Space) (w : ℝ → E)
    (hQ : HasDerivWithinAt Q (A.comp (Q t)) S t)
    (hm : m ≠ 0) (hRange : Set.range (Q t) = {x : Space | ⟪m,x⟫ = 0})
    (hUnit : IsUnit (gramOperator (Q t)))
    (hw : HasDerivWithinAt w (-(2:ℝ) • Ring.inverse (gramOperator (Q t))
      ((Q t).adjoint (A (Q t (w t))))) S t) :
    let u (r : ℝ) := Q r (w r)
    ⟪m,u t⟫ = 0 ∧ HasDerivWithinAt u (amplitudeRhs A m (u t)) S t := by
  intro u
  have hU : ⟪m,u t⟫ = 0 := by
    have h : u t ∈ Set.range (Q t) := ⟨w t,rfl⟩
    rw [hRange] at h
    exact h
  refine ⟨hU,?_⟩
  have hDeriv := hQ.clm_apply hw
  change HasDerivWithinAt u (A (u t)+Q t (-(2:ℝ) • Ring.inverse (gramOperator (Q t))
    ((Q t).adjoint (A (u t))))) S t at hDeriv
  rw [map_smul,← gramProjection_apply,gramProjection_eq_sub_normal (Q t) hUnit m hm hRange] at hDeriv
  apply hDeriv.congr_deriv
  dsimp only [amplitudeRhs]
  simp only [smul_sub,smul_smul,mul_div_assoc]
  module

end ChaplyginBlowup.Ray
