import ChaplyginBlowup.NewtonIterationOnRadii
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The finite-base realization of the actual ordered bilinear residual
provides its Fréchet derivative and the exact quadratic Newton term. -/

noncomputable section

open ContinuousLinearMap
namespace ChaplyginBlowup.Newton

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem translatedQuadraticResidual_hasFDerivAt_and_exactTaylor
    (L : E →L[ℝ] F) (B : E →L[ℝ] E →L[ℝ] F) (base : E) :
    let N (z : E) := L (base+z)+B (base+z) (base+z)
    let D (z : E) := L+B (base+z)+B.flip (base+z)
    (∀ z, HasFDerivAt N (D z) z) ∧
    ∀ z h, N (z+h) = N z+D z h+B h h := by
  intro N D
  constructor
  · intro z
    have hi : HasFDerivAt (fun y => base+y) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).const_add base
    have hB := (B.hasFDerivAt.comp z hi).clm_apply hi
    have hL := L.hasFDerivAt.comp z hi
    simpa only [D,N,ContinuousLinearMap.comp_id,Function.comp_def,add_assoc] using hL.fun_add hB
  · intro z h
    have hEq : base+(z+h) = (base+z)+h := (add_assoc _ _ _).symm
    change L (base+(z+h))+B (base+(z+h)) (base+(z+h)) = _
    rw [hEq]
    simp only [N,D,map_add,add_apply,flip_apply]
    abel

end ChaplyginBlowup.Newton
