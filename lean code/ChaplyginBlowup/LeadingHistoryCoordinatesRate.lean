import ChaplyginBlowup.TransverseHistoryPhysicalAmplitude

/-! In the fixed transported frame, the actual historical ray amplitude
has the homogeneous normalized rate. The oblique inverse of the frame is
used only on vectors in the transported plane. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray

open Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 8400000 in
theorem leadingHistory_coordinates_hasDerivWithinAt
    (Q : Space →L[ℝ] Space) (m : Space) (hm : m ≠ 0)
    (F : E →L[ℝ] Space) (hUnit : IsUnit (gramOperator F))
    (hRange : range F = {x : Space | ⟪m,x⟫ = 0})
    (R : ℝ → Space →L[ℝ] E) (u : ℝ → Space) {t : ℝ} {S : Set ℝ}
    (hLeft : ∀ z, R t (F z) = z)
    (hReconstruct : F (R t (u t)) = u t)
    (hR : HasDerivWithinAt R (-(R t).comp Q) S t)
    (hu : HasDerivWithinAt u (amplitudeRhs Q m (u t)) S t) :
    let P := (Ring.inverse (gramOperator F)).comp F.adjoint
    HasDerivWithinAt (fun s => R s (u s)) (-(2:ℝ) • P (Q (F (R t (u t))))) S t := by
  intro P
  rw [hReconstruct]
  have hProject : F (P (Q (u t))) = Q (u t)-(⟪m,Q (u t)⟫/‖m‖^2) • m := by
    exact gramProjection_eq_sub_normal F hUnit m hm hRange (Q (u t))
  have hP : R t (Q (u t)-(⟪m,Q (u t)⟫/‖m‖^2) • m) = P (Q (u t)) := by
    rw [← hProject,hLeft]
  apply (hR.clm_apply hu).congr_deriv
  rw [← hP]
  simp only [neg_apply,comp_apply,amplitudeRhs,map_add,map_sub,map_neg,map_smul,mul_div_assoc]
  module

end ChaplyginBlowup.Ray
