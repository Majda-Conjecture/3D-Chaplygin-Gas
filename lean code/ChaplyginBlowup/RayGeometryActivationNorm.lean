import ChaplyginBlowup.OpenAIGeometry.Assembly

/-! The actual activation ray and its positive geometric scale differ by
at most the already paid normalized initial error. -/

noncomputable section
open Set
namespace EulerPacketMovingFrame
open EulerPacketRay

theorem PhysicalGeometryData.activation_ray_norm_le_twice_scale {α : Type*}
    (D : PhysicalGeometryData α) (i : α) : ‖D.r i D.t₀‖ ≤ 2*D.s₀ := by
  have ht : D.time 0 = D.t₀ := by simp [PhysicalGeometryData.time,physicalTime]
  have inside : D.time 0 ∈ D.S := D.time_mem ⟨le_rfl,D.horizon_pos.le⟩
  have bounds := scaledRay_norm_le_norm3 D.m D.v (D.r i) D.ray_scale_pos D.epsilon_pos D.epsilon_le_one
    (D.old_ray_nonzero _ inside) (D.old_velocity_nonzero _ inside) (D.old_tangent _ inside)
  change ‖D.r i (D.time 0)‖ ≤ D.s₀*norm3 (D.ray i 0 0) (D.ray i 0 1) (D.ray i 0 2) at bounds
  have hInitial : norm3 (D.ray i 0 0) (D.ray i 0 1) (D.ray i 0 2-1) ≤ D.error :=
    D.initial_ray_error i
  have hLast : |D.ray i 0 2| ≤ |D.ray i 0 2-1|+1 := by
    have h := abs_add_le (D.ray i 0 2-1) (1:ℝ)
    simpa only [sub_add_cancel,abs_one] using h
  rw [ht] at bounds
  calc
    _ ≤ D.s₀*norm3 (D.ray i 0 0) (D.ray i 0 1) (D.ray i 0 2) := bounds
    _ ≤ D.s₀*2 := by
      apply mul_le_mul_of_nonneg_left _ D.ray_scale_pos.le
      dsimp only [norm3] at hInitial ⊢
      linarith only [hInitial,hLast,D.error_le_one]
    _ = _ := mul_comm _ _

end EulerPacketMovingFrame
