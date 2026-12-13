import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity
import ChaplyginBlowup.LagrangianPiolaTransport

/-! The perturbation in the physical velocity is pulled back to the
labels of the prepared flow, as in the low-order neighborhood proof. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

/-- The velocity of the correction flow in the labels of the prepared flow. -/
def newtonRelativeVelocity (X w : SpaceTime → Space) (z : SpaceTime) : Space :=
  inverseFlowJacobian X z (w (z.1,X z))

theorem norm_velocityJacobian_newtonRelativeVelocity_le {X w : SpaceTime → Space} {t : ℝ} {y : Space}
    (hX : DifferentiableAt ℝ (fun x => X (t,x)) y)
    (hw : DifferentiableAt ℝ (fun x => w (t,x)) (X (t,y)))
    (hInv : DifferentiableAt ℝ (fun x => inverseFlowJacobian X (t,x)) y) :
    ‖velocityJacobian (newtonRelativeVelocity X w) (t,y)‖ ≤
      (‖fderiv ℝ (fun x => inverseFlowJacobian X (t,x)) y‖+
        ‖inverseFlowJacobian X (t,y)‖*‖velocityJacobian X (t,y)‖)*
      max ‖w (t,X (t,y))‖ ‖velocityJacobian w (t,X (t,y))‖ := by
  let G (x : Space) := inverseFlowJacobian X (t,x)
  let g (x : Space) := w (t,X (t,x))
  let M := max ‖g y‖ ‖velocityJacobian w (t,X (t,y))‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hPath := hw.hasFDerivAt.comp y hX.hasFDerivAt
  have hg : DifferentiableAt ℝ g y := hPath.differentiableAt
  have hDg : fderiv ℝ g y = (velocityJacobian w (t,X (t,y))).comp (velocityJacobian X (t,y)) :=
    hPath.fderiv
  change ‖fderiv ℝ (fun x => G x (g x)) y‖ ≤ (‖fderiv ℝ G y‖+‖G y‖*‖velocityJacobian X (t,y)‖)*M
  apply opNorm_le_bound _ (mul_nonneg (by positivity) hM)
  intro p
  rw [fderiv_clm_apply hInv hg,add_apply,hDg,comp_apply,flip_apply,
    add_comm (G y _) (fderiv ℝ G y p (g y))]
  rw [add_mul,add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ‖fderiv ℝ G y p‖*‖g y‖ := (fderiv ℝ G y p).le_opNorm _
      _ ≤ (‖fderiv ℝ G y‖*‖p‖)*M :=
        mul_le_mul ((fderiv ℝ G y).le_opNorm p) (le_max_left _ _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hp := (velocityJacobian X (t,y)).le_opNorm p
    have hw' := (velocityJacobian w (t,X (t,y))).le_opNorm (velocityJacobian X (t,y) p)
    calc
      _ ≤ ‖G y‖*‖velocityJacobian w (t,X (t,y)) (velocityJacobian X (t,y) p)‖ := (G y).le_opNorm _
      _ ≤ ‖G y‖*(M*(‖velocityJacobian X (t,y)‖*‖p‖)) :=
        mul_le_mul_of_nonneg_left (hw'.trans
          (mul_le_mul (le_max_right _ _) hp (norm_nonneg _) hM)) (norm_nonneg _)
      _ = _ := by ring

/-- Composing the prepared flow with the correction flow solves the
particle ODE for the sum of the prepared and correcting velocities. -/
theorem hasDerivWithinAt_comp_newtonRelativeFlow {T t : ℝ} {X v w : SpaceTime → Space} {Y : ℝ → Space}
    (hX : DifferentiableAt ℝ X (t,Y t))
    (hRate : fderiv ℝ X (t,Y t) (1,0) = v (t,X (t,Y t)))
    (hInv : ∀ p : Space, velocityJacobian X (t,Y t) (inverseFlowJacobian X (t,Y t) p) = p)
    (hY : HasDerivWithinAt Y (newtonRelativeVelocity X w (t,Y t)) (Icc 0 T) t) :
    HasDerivWithinAt (fun s => X (s,Y s)) ((v+w) (t,X (t,Y t))) (Icc 0 T) t := by
  let b := newtonRelativeVelocity X w (t,Y t)
  have hPair : HasDerivWithinAt (fun s => (s,Y s)) (1,b) (Icc 0 T) t :=
    (hasDerivWithinAt_id t (Icc 0 T)).prodMk hY
  have h := hX.hasFDerivAt.comp_hasDerivWithinAt t hPair
  have hVel : fderiv ℝ X (t,Y t) (0,b) = w (t,X (t,Y t)) := by
    have hJ := velocityJacobian_apply hX b
    unfold directional at hJ
    rw [← hJ]
    exact hInv _
  have hComp : fderiv ℝ X (t,Y t) (1,b) = (v+w) (t,X (t,Y t)) := by
    rw [show ((1,b):SpaceTime) = (1,0)+(0,b) by simp,map_add,hRate,hVel]
    rfl
  rw [hComp] at h
  exact h

end ChaplyginBlowup.Acoustic
