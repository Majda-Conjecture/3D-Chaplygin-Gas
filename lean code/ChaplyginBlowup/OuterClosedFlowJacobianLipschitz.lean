import ChaplyginBlowup.ClosedSlabFlowFirstJacobianBounds

/-! The spatial variation of the Jacobian is obtained from
`J_x⁻¹ J_y`. Its rate involves the difference of velocity gradients
along the two actual paths. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Acoustic

theorem ClosedSlabFlowRegularity.lipschitz_jacobian_of_lipschitz_velocityJacobian
    {T : ℝ} (hT : 0 ≤ T) {X v : SpaceTime → Space}
    (hX : ClosedSlabFlowRegularity T X v) (hInit : ∀ x, X (0,x) = x)
    (K H : ℝ≥0)
    (caps : ∀ t ∈ Icc 0 T, ∀ x,
      ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K)
    (hLip : ∀ t ∈ Icc 0 T, LipschitzWith K (fun x => X (t,x)))
    (hDv : ∀ t ∈ Icc 0 T, LipschitzWith H (fun x => velocityJacobian v (t,x))) :
    ∀ t ∈ Icc 0 T, LipschitzWith (⟨T,hT⟩*H*K^4) (fun x => velocityJacobian X (t,x)) := by
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro y x
  let F (s : ℝ) (u : Space) := velocityJacobian X (s,u)
  let P (s : ℝ) (u : Space) := inverseFlowJacobian X (s,u)
  let A (s : ℝ) (u : Space) := velocityJacobian v (s,X (s,u))
  let W (s : ℝ) := P s x*F s y
  let R (s : ℝ) := P s x*(A s y-A s x)*F s y
  have J₀ (u : Space) : F 0 u = 1 := by
    change fderiv ℝ (fun z => X (0,z)) u = _
    rw [show (fun z => X (0,z)) = id from funext hInit,fderiv_id]
    rfl
  have W₀ : W 0 = 1 := by
    change Ring.inverse (F 0 x)*F 0 y = 1
    simp only [J₀,Ring.inverse_one,mul_one]
  have rate (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt W (R s) (Icc 0 T) s := by
    have dF (u : Space) : HasDerivWithinAt (fun r => F r u) (A s u*F s u) (Icc 0 T) s :=
      hX.jacobian_rate ⟨s,hs⟩ u
    have dP := inverseFlowJacobian_hasDerivWithinAt_of_jacobian (dF x) (hX.jacobian_isUnit ⟨s,hs⟩ x)
    apply (dP.mul (dF y)).congr_deriv
    change -(P s x*A s x)*F s y+P s x*(A s y*F s y) = R s
    simp only [R,sub_eq_neg_add,mul_add,add_mul,← mul_assoc]
    rw [neg_mul_eq_mul_neg (P s x) (A s x)]
  have rateBound (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖R s‖ ≤ ((H:ℝ)*(K:ℝ)^3)*dist y x := by
    have dv := (hDv s hs).dist_le_mul (X (s,y)) (X (s,x))
    rw [dist_eq_norm] at dv
    have a : ‖A s y-A s x‖ ≤ (H:ℝ)*((K:ℝ)*dist y x) :=
      dv.trans (mul_le_mul_of_nonneg_left ((hLip s hs).dist_le_mul y x) H.coe_nonneg)
    calc
      ‖R s‖ ≤ (‖P s x‖*‖A s y-A s x‖)*‖F s y‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((K:ℝ)*((H:ℝ)*((K:ℝ)*dist y x)))*(K:ℝ) :=
        mul_le_mul (mul_le_mul (caps s hs x).2 a (norm_nonneg _) K.coe_nonneg)
          (caps s hs y).1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have move := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    rate rateBound (left_mem_Icc.mpr hT) ht
  rw [W₀,sub_zero,Real.norm_of_nonneg ht.1] at move
  have read : F t y-F t x = F t x*(W t-1) := by
    change F t y-F t x = F t x*(P t x*F t y-1)
    have hI : F t x*P t x = 1 := Ring.mul_inverse_cancel _ (hX.jacobian_isUnit ⟨t,ht⟩ x)
    rw [mul_sub,← mul_assoc,hI,one_mul,mul_one]
  change dist (F t y) (F t x) ≤ _
  rw [dist_eq_norm,read]
  calc
    _ ≤ ‖F t x‖*‖W t-1‖ := norm_mul_le _ _
    _ ≤ (K:ℝ)*((((H:ℝ)*(K:ℝ)^3)*dist y x)*t) :=
      mul_le_mul (caps t ht x).1 move (norm_nonneg _) K.coe_nonneg
    _ ≤ (K:ℝ)*((((H:ℝ)*(K:ℝ)^3)*dist y x)*T) := by gcongr; exact ht.2
    _ = _ := by
      change _ = (T*(H:ℝ)*(K:ℝ)^4)*dist y x
      ring

theorem ClosedSlabFlowRegularity.norm_second_spatial_derivative_le
    {T : ℝ} (hT : 0 ≤ T) {X v : SpaceTime → Space}
    (hX : ClosedSlabFlowRegularity T X v) (hInit : ∀ x, X (0,x) = x)
    (K H : ℝ≥0)
    (caps : ∀ t ∈ Icc 0 T, ∀ x,
      ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K)
    (hLip : ∀ t ∈ Icc 0 T, LipschitzWith K (fun x => X (t,x)))
    (hDv : ∀ t ∈ Icc 0 T, LipschitzWith H (fun x => velocityJacobian v (t,x))) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => X (t,y)) x‖ ≤ T*(H:ℝ)*(K:ℝ)^4 := by
  intro t ht x
  have hl := hX.lipschitz_jacobian_of_lipschitz_velocityJacobian hT hInit K H caps hLip hDv t ht
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := x) hl
  change ‖fderiv ℝ (fderiv ℝ (fun y => X (t,y))) x‖ ≤ T*(H:ℝ)*(K:ℝ)^4 at h
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] at h
  exact h

end ChaplyginBlowup.Acoustic
