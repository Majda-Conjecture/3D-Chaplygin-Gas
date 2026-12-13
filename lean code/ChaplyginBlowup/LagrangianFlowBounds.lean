import ChaplyginBlowup.LagrangianPiolaTransport
import Mathlib.Analysis.ODE.Gronwall

/-! The spatial differential of an initialized flow and its inverse. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Matrix

namespace ChaplyginBlowup.Acoustic

/-- The determinant of the initialized actual flow stays positive on a
closed slab when the background and flow have two joint derivatives. -/
theorem flowDeterminant_pos_of_contDiffTwo {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ b, X (0,b) = b) {T t : ℝ} {a : Space}
    (hSlab : ∀ s ∈ Icc 0 T, (s,a) ∈ O) (ht : t ∈ Icc 0 T) :
    0 < (Piola.jacobian (fun b => X (t,b)) a).det := by
  have h := lagrangianMass_eq_initial_mul_exp_of_contDiffTwo hO hU hX hv
    (ρ := fun _ => (1:ℝ)) contDiffOn_const (fun _ _ => one_ne_zero) hmap hflow hinit hSlab ht
  simp only [lagrangianMass,one_mul] at h
  rw [h]
  exact Real.exp_pos _

theorem flowJacobian_hasDerivAt_of_contDiffTwo
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => velocityJacobian X (s, a))
      (velocityJacobian v (flowLift X (t, a)) * velocityJacobian X (t, a)) t := by
  have hd := ((jacobian_contDiffOn_one_of_two hO hX).contDiffAt
    (hO.mem_nhds ht)).differentiableAt one_ne_zero
  have h := hasDerivAt_timeSlice (z := (t, a)) hd
  rwa [flowJacobian_time_of_contDiffTwo hO hU hX (hv.of_le (by norm_num)) hmap hflow ht] at h

theorem flowJacobian_norm_bounds_of_contDiffTwo
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ b, X (0, b) = b)
    {T t K : ℝ} {a : Space} (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O)
    (hK : ∀ s ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (s, a))‖ ≤ K)
    (ht : t ∈ Icc 0 T) :
    ‖velocityJacobian X (t, a)‖ ≤ Real.exp (K * t) ∧
      ‖inverseFlowJacobian X (t, a)‖ ≤ Real.exp (K * t) := by
  let F (s : ℝ) := velocityJacobian X (s, a)
  let A (s : ℝ) := velocityJacobian v (flowLift X (s, a))
  let P (s : ℝ) := inverseFlowJacobian X (s, a)
  have hF (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt F (A s * F s) s :=
    flowJacobian_hasDerivAt_of_contDiffTwo hO hU hX hv hmap hflow (hSlab s hs)
  have hP (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt P (-(P s * A s)) s := by
    have hXd := (hX.contDiffAt (hO.mem_nhds (hSlab s hs))).differentiableAt (by norm_num)
    have hdet := flowDeterminant_pos_of_contDiffTwo hO hU hX hv hmap hflow hinit hSlab hs
    exact inverseFlowJacobian_hasDerivAt_of_contDiffTwo hO hU hX (hv.of_le (by norm_num)) hmap hflow (hSlab s hs)
      (flowJacobian_isUnit hXd hdet.ne')
  have hF₀ : F 0 = 1 := by
    change fderiv ℝ (fun b => X (0, b)) a = _
    rw [show (fun b => X (0, b)) = id from funext hinit, fderiv_id]
    rfl
  have hP₀ : P 0 = 1 := by
    change Ring.inverse (F 0) = _
    simp [hF₀]
  have hnormOne : ‖(1 : Space →L[ℝ] Space)‖ ≤ 1 := norm_id_le
  have hboundF (s : ℝ) (hs : s ∈ Ico 0 T) : ‖A s * F s‖ ≤ K * ‖F s‖ + 0 := by
    rw [add_zero]
    exact (norm_mul_le _ _).trans <|
      mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _)
  have hboundP (s : ℝ) (hs : s ∈ Ico 0 T) : ‖-(P s * A s)‖ ≤ K * ‖P s‖ + 0 := by
    rw [norm_neg, add_zero, mul_comm K]
    exact (norm_mul_le _ _).trans <|
      mul_le_mul_of_nonneg_left (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _)
  have hfBound := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (hF₀.symm ▸ hnormOne) hboundF t ht
  have hpBound := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (hP s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hP s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (hP₀.symm ▸ hnormOne) hboundP t ht
  rw [sub_zero, gronwallBound_ε0, one_mul] at hfBound hpBound
  exact ⟨hfBound, hpBound⟩

section Flow

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
  {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
  (hmap : MapsTo (flowLift X) O U)
  (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)

include hO hU hX hv hmap hflow in
theorem flowDeterminant_pos (hinit : ∀ b, X (0, b) = b)
    {T t : ℝ} {a : Space} (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O) (ht : t ∈ Icc 0 T) :
    0 < (Piola.jacobian (fun b => X (t, b)) a).det := by
  exact flowDeterminant_pos_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))) hmap hflow hinit hSlab ht

include hO hU hX hv hmap hflow in
theorem flowJacobian_hasDerivAt {t : ℝ} {a : Space} (ht : (t, a) ∈ O) :
    HasDerivAt (fun s => velocityJacobian X (s, a))
      (velocityJacobian v (flowLift X (t, a)) * velocityJacobian X (t, a)) t :=
  flowJacobian_hasDerivAt_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hmap hflow ht

include hO hU hX hv hmap hflow in
theorem flowJacobian_norm_bounds (hinit : ∀ b, X (0, b) = b)
    {T t K : ℝ} {a : Space} (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O)
    (hK : ∀ s ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (s, a))‖ ≤ K)
    (ht : t ∈ Icc 0 T) :
    ‖velocityJacobian X (t, a)‖ ≤ Real.exp (K * t) ∧
      ‖inverseFlowJacobian X (t, a)‖ ≤ Real.exp (K * t) :=
  flowJacobian_norm_bounds_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hmap hflow hinit hSlab hK ht

end Flow

end ChaplyginBlowup.Acoustic
