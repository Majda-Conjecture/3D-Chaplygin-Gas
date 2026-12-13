import ChaplyginBlowup.Ray
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! In the same fixed initial transverse plane the momentum is the
Gram matrix times the amplitude coefficient. Its derivative uses a
constant skew form, which allows polynomial history comparison. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem hasDerivAt_adjoint {Q : ℝ → E →L[ℝ] F} {dQ : E →L[ℝ] F} {t : ℝ}
    (hQ : HasDerivAt Q dQ t) :
    HasDerivAt (fun s => (Q s).adjoint) dQ.adjoint t := by
  let A : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  exact A.hasFDerivAt.comp_hasDerivAt t hQ

def historySkew (Q dQ : E →L[ℝ] F) : E →L[ℝ] E :=
  dQ.adjoint.comp Q-Q.adjoint.comp dQ

set_option maxHeartbeats 5100000 in
theorem historySkew_hasDerivAt_zero {Q dQ : ℝ → E →L[ℝ] F} {H : F →L[ℝ] F} {t : ℝ}
    (hQ : HasDerivAt Q (dQ t) t)
    (hdQ : HasDerivAt dQ (-(H.comp (Q t))) t)
    (hH : H.adjoint = H) :
    HasDerivAt (fun s => historySkew (Q s) (dQ s)) 0 t := by
  have h := ((hasDerivAt_adjoint hdQ).clm_comp hQ).sub ((hasDerivAt_adjoint hQ).clm_comp hdQ)
  apply h.congr_deriv
  simp only [map_neg,adjoint_comp,hH,neg_comp,comp_neg,comp_assoc]
  abel

set_option maxHeartbeats 5800000 in
theorem historyPulledMomentum_hasDerivAt {Q : ℝ → E →L[ℝ] Space}
    {M : Space →L[ℝ] Space} {m : Space} {u : ℝ → Space} {dQ : E →L[ℝ] Space} {t : ℝ}
    (hQ : HasDerivAt Q dQ t) (hMQ : dQ = M.comp (Q t))
    (hu : HasDerivAt u (amplitudeRhs M m (u t)) t)
    (hTan : ∀ e : E, ⟪m,Q t e⟫ = 0) (w : E) (hw : u t = Q t w) :
    HasDerivAt (fun s => (Q s).adjoint (u s)) (historySkew (Q t) dQ w) t := by
  have hNormal : (Q t).adjoint m = 0 := by
    apply ext_inner_right ℝ
    intro e
    rw [adjoint_inner_left,inner_zero_left,hTan]
  have h := (hasDerivAt_adjoint hQ).clm_apply hu
  apply h.congr_deriv
  rw [hw]
  change dQ.adjoint (Q t w) + (Q t).adjoint (amplitudeRhs M m (Q t w)) =
    dQ.adjoint (Q t w) - (Q t).adjoint (dQ w)
  simp only [amplitudeRhs,map_add,map_neg,map_smul,hNormal,smul_zero,add_zero,
    sub_eq_add_neg,hMQ,comp_apply]

end ChaplyginBlowup.Ray
