import ChaplyginBlowup.OpenAIGeometry.PhysicalBounds

/-! The true parent gradient on each ray is controlled by its shear
decomposition. The actual first target clock sets the scale on the
whole normalized horizon, including at the original target frame. -/

noncomputable section

open Set EulerPacketMovingFrame EulerPacketNormalizedPrimary InnerProductSpace

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 6500000 in
/-- The shear motion and error bounds control the parent at every
packet label over its full normalized time interval. -/
theorem physicalGeometry_parent_gradient_le_shear_on_horizon {ι : Type*}
    (D : PhysicalGeometryData ι) (ξ : ι) {τ : ℝ} (hτ : τ ∈ Icc 0 D.H) :
    ‖D.M ξ (D.time τ)‖ ≤ 3*(D.a/D.ε^2) := by
  let t := D.time τ
  let h := primaryShear D.c D.m D.v t
  have motion := physical_shear_motion_bound D.a_lower D.epsilon_pos D.Theta_lower D.G_lower
    D.d_nonneg D.error_le_one D.time_maps D.B_derivative D.old_ray_equation D.old_velocity_equation
    D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.B_bound D.B_derivative_bound
    (D.E_bound ξ) D.initial_coupling D.initial_tilt D.initial_shear
  have close : |D.ε^2*h/D.a-1| ≤ D.error :=
    motion.2 τ ⟨hτ.1,hτ.2.trans D.horizon_le_Theta⟩
  have shear : |h| ≤ 2*(D.a/D.ε^2) := by
    have bound : |D.ε^2*h/D.a| ≤ 2 := calc
      _ = |(D.ε^2*h/D.a-1)+1| := by rw [sub_add_cancel]
      _ ≤ |D.ε^2*h/D.a-1| + |(1:ℝ)| := abs_add_le _ _
      _ ≤ 2 := by rw [abs_one]; linarith only [close,D.error_le_one]
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos D.a_pos] at bound
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos D.epsilon_pos _)).mpr
    nlinarith only [(div_le_iff₀ D.a_pos).mp bound]
  have t_mem : t ∈ D.S := D.time_mem hτ
  let R := rankOne ℝ (unit (D.v t)) (unit (D.m t))
  have unitR : ‖R‖ = 1 := by
    dsimp only [R]
    rw [norm_rankOne,unit_norm (D.old_velocity_nonzero _ t_mem),unit_norm (D.old_ray_nonzero _ t_mem),one_mul]
  have rank : ‖h • R‖ ≤ 2*(D.a/D.ε^2) := by rw [norm_smul,Real.norm_eq_abs,unitR,mul_one]; exact shear
  have small : D.G+D.d ≤ D.a/D.ε^2 := by
    have hGD : 0 ≤ D.G+D.d := by linarith only [D.G_lower,D.d_nonneg]
    have hε' : D.ε^2 ≤ D.ε := by
      simpa only [pow_two] using mul_le_of_le_one_right D.epsilon_pos.le D.epsilon_le_one
    have h60 : 1 ≤ 60*D.target := by linarith only [D.target_one]
    apply (le_div_iff₀ (pow_pos D.epsilon_pos _)).mpr
    calc
      _ ≤ (D.G+D.d)*D.ε := mul_le_mul_of_nonneg_left hε' hGD
      _ ≤ ((D.G+D.d)*D.ε)*(60*D.target) :=
        le_mul_of_one_le_right (mul_nonneg hGD D.epsilon_pos.le) h60
      _ = (60*(D.G+D.d)*D.target)*D.ε := by ring
      _ ≤ D.a := D.compression_guard.le
  have hSplit : D.M ξ t = D.B t+h • R+D.E ξ t := D.parent_decomposition ξ t t_mem
  change ‖D.M ξ t‖ ≤ _
  rw [hSplit]
  have tri := (norm_add_le (D.B t+h • R) (D.E ξ t)).trans
    (add_le_add (norm_add_le (D.B t) (h • R)) le_rfl)
  have cap := add_le_add (add_le_add (D.B_bound t t_mem) rank) (D.E_bound ξ t t_mem)
  exact tri.trans (cap.trans (by linarith only [small]))

set_option maxHeartbeats 6500000 in
theorem physicalGeometry_target_parent_gradient_le_shear {ι : Type*}
    (D : PhysicalGeometryData ι) :
    ‖D.M D.center D.targetTime‖ ≤ 3*(D.a/D.ε^2) :=
  physicalGeometry_parent_gradient_le_shear_on_horizon D D.center ⟨D.target_pos.le,D.target_le_horizon⟩

set_option maxHeartbeats 6500000 in
theorem physicalGeometry_first_parent_gradient_le_on_horizon {ι : Type*}
    (D : PhysicalGeometryData ι) {X : ℝ} (hX : 0 < X) (hΘ : D.Θ ≤ 4*X^2)
    (hStart : D.t₀ = 0) (hClock : D.targetTime = (X^(498:ℕ))⁻¹)
    (ξ : ι) {τ : ℝ} (hτ : τ ∈ Icc 0 D.H) :
    ‖D.M ξ (D.time τ)‖ ≤ 96*X^1000 := by
  let W : ℝ := (X^(498:ℕ))⁻¹
  have hp : 0 < W := inv_pos.mpr (pow_pos hX _)
  have clock : D.ε/D.a*D.target = W := by
    change D.t₀+(D.ε/D.a)*D.target = W at hClock
    simpa only [hStart,zero_add] using hClock
  have heq : D.ε = (D.a*W)/D.target := by
    apply (eq_div_iff D.target_pos.ne').mpr
    have h := (div_mul_eq_mul_div D.ε D.a D.target).symm.trans clock
    exact (div_eq_iff D.a_pos.ne').mp h |>.trans (mul_comm _ _)
  have hCap : D.a/D.ε^2 ≤ 32*X^1000 := calc
    _ = D.target^2/(D.a*W^2) := by
      rw [heq]
      field_simp [D.a_pos.ne',hp.ne',D.target_pos.ne']
    _ ≤ (4*X^2)^2/((1/2:ℝ)*W^2) := by
      have hT := pow_le_pow_left₀ D.target_pos.le (D.target_le_Theta.trans hΘ) 2
      have hW : (1/2:ℝ)*W^2 ≤ D.a*W^2 := mul_le_mul_of_nonneg_right D.a_lower (sq_nonneg _)
      exact (div_le_div_of_nonneg_right hT (mul_nonneg D.a_pos.le (sq_nonneg W))).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) (pow_pos hp 2)) hW)
    _ = 32*X^1000 := by
      dsimp only [W]
      field_simp [hX.ne']
      ring
  exact (physicalGeometry_parent_gradient_le_shear_on_horizon D ξ hτ).trans
    ((mul_le_mul_of_nonneg_left hCap (by norm_num)).trans_eq (by ring))

set_option maxHeartbeats 6500000 in
theorem physicalGeometry_first_parent_gradient_le_at_target {ι : Type*}
    (D : PhysicalGeometryData ι) {X : ℝ} (hX : 0 < X) (hΘ : D.Θ ≤ 4*X^2)
    (hStart : D.t₀ = 0) (hClock : D.targetTime = (X^(498:ℕ))⁻¹) :
    ‖D.M D.center D.targetTime‖ ≤ 96*X^1000 := by
  exact physicalGeometry_first_parent_gradient_le_on_horizon D hX hΘ hStart hClock D.center
    ⟨D.target_pos.le,D.target_le_horizon⟩

end ChaplyginBlowup.Ray
