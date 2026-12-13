import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ClosedSlabFlowRates
import Mathlib.Analysis.ODE.Gronwall

/-! Gronwall on the actual closed paths gives the two first-derivative
bounds used for the relative flow. -/

noncomputable section

open Set ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

theorem ClosedSlabFlowRegularity.norm_jacobians_le_exp {T K : ℝ}
    {X v : SpaceTime → Space} (h : ClosedSlabFlowRegularity T X v)
    (hStart : ∀ a, X (0,a) = a)
    (hK : ∀ t ∈ Icc 0 T, ∀ x, ‖velocityJacobian v (t,x)‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Space) :
    ‖velocityJacobian X (t,a)‖ ≤ Real.exp (K*t) ∧
      ‖inverseFlowJacobian X (t,a)‖ ≤ Real.exp (K*t) := by
  let F (s : ℝ) := velocityJacobian X (s,a)
  let P (s : ℝ) := inverseFlowJacobian X (s,a)
  let A (s : ℝ) := velocityJacobian v (flowLift X (s,a))
  let I := Icc (0:ℝ) T
  have hF (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt F (A s*F s) I s := h.jacobian_rate ⟨s,hs⟩ a
  have hP (s : ℝ) (hs : s ∈ I) : HasDerivWithinAt P (-(P s*A s)) I s :=
    inverseFlowJacobian_hasDerivWithinAt_of_jacobian (hF s hs) (h.jacobian_isUnit ⟨s,hs⟩ a)
  have hF₀ : F 0 = 1 := by
    change fderiv ℝ (fun x => X (0,x)) a = _
    rw [show (fun x => X (0,x)) = _root_.id from funext hStart,fderiv_id]
    rfl
  have hP₀ : P 0 = 1 := by
    change Ring.inverse (F 0) = _
    simp [hF₀]
  have hFbound (s : ℝ) (hs : s ∈ Ico 0 T) : ‖A s*F s‖ ≤ K*‖F s‖+0 := by
    rw [add_zero]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs) (X (s,a))) (norm_nonneg _))
  have hPbound (s : ℝ) (hs : s ∈ Ico 0 T) : ‖-(P s*A s)‖ ≤ K*‖P s‖+0 := by
    rw [norm_neg,add_zero,mul_comm K]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hK s (Ico_subset_Icc_self hs) (X (s,a))) (norm_nonneg _))
  have hFout := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hF s hs).continuousWithinAt)
    (fun s hs => (hF s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (show ‖F 0‖ ≤ 1 by rw [hF₀]; exact norm_id_le) hFbound t ht
  have hPout := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hP s hs).continuousWithinAt)
    (fun s hs => (hP s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (show ‖P 0‖ ≤ 1 by rw [hP₀]; exact norm_id_le) hPbound t ht
  simpa only [F,P,sub_zero,gronwallBound_ε0,one_mul] using And.intro hFout hPout

/-- The two Jacobian bounds for the composition are multiplied by the
corresponding bounds of the relative flow, evaluated in the same labels. -/
theorem norm_flowJacobians_comp_le {X Y : SpaceTime → Space} {t : ℝ} {a : Space}
    (hY : DifferentiableAt ℝ (fun x => Y (t,x)) a)
    (hX : DifferentiableAt ℝ (fun x => X (t,x)) (Y (t,a)))
    (hYU : IsUnit (velocityJacobian Y (t,a))) (hXU : IsUnit (velocityJacobian X (t,Y (t,a)))) :
    let Z (z : SpaceTime) := X (z.1,Y z)
    ‖velocityJacobian Z (t,a)‖ ≤ ‖velocityJacobian X (t,Y (t,a))‖*‖velocityJacobian Y (t,a)‖ ∧
    ‖inverseFlowJacobian Z (t,a)‖ ≤
      ‖inverseFlowJacobian Y (t,a)‖*‖inverseFlowJacobian X (t,Y (t,a))‖ := by
  intro Z
  let F := velocityJacobian X (t,Y (t,a))
  let P := velocityJacobian Y (t,a)
  have hPath := hX.hasFDerivAt.comp a hY.hasFDerivAt
  have hZ : velocityJacobian Z (t,a) = F*P := hPath.fderiv
  have hFP : IsUnit (F*P) := hXU.mul hYU
  have hInv : Ring.inverse (F*P) = Ring.inverse P*Ring.inverse F := by
    have hID : (F*P)*(Ring.inverse P*Ring.inverse F) = 1 := calc
      _ = F*((P*Ring.inverse P)*Ring.inverse F) := by simp only [mul_assoc]
      _ = 1 := by rw [Ring.mul_inverse_cancel _ hYU,one_mul,Ring.mul_inverse_cancel _ hXU]
    calc
      _ = Ring.inverse (F*P)*((F*P)*(Ring.inverse P*Ring.inverse F)) := by rw [hID,mul_one]
      _ = _ := Ring.inverse_mul_cancel_left _ _ hFP
  constructor
  · rw [hZ]
    exact norm_mul_le _ _
  · change ‖Ring.inverse (velocityJacobian Z (t,a))‖ ≤ ‖Ring.inverse P‖*‖Ring.inverse F‖
    rw [hZ,hInv]
    exact norm_mul_le _ _

end ChaplyginBlowup.Acoustic
