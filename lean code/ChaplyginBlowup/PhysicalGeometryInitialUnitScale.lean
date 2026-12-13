import ChaplyginBlowup.OpenAIGeometry.PhysicalBounds

/-! The initial phase covector of the first packet has unit norm.
Its exact initial normalization controls the ray scale that appears
in the amplitude cap. -/

noncomputable section

open Set EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketRay

namespace ChaplyginBlowup.Ray

theorem PhysicalGeometryData.initial_scale_lower_of_unit {ι : Type*} (D : PhysicalGeometryData ι)
    (ht : D.t₀ ∈ D.S) (ξ : ι) (hUnit : ‖D.r ξ D.t₀‖ = 1) :
    (1:ℝ)/2 ≤ D.s₀ := by
  let R := D.ray ξ 0
  have htime : physicalTime D.t₀ D.a D.ε 0 = D.t₀ := by simp [physicalTime]
  have h := scaledRay_norm_le_norm3 D.m D.v (D.r ξ) D.ray_scale_pos D.epsilon_pos D.epsilon_le_one
    (τ := 0) (by rw [htime]; exact D.old_ray_nonzero D.t₀ ht)
    (by rw [htime]; exact D.old_velocity_nonzero D.t₀ ht)
    (by rw [htime]; exact D.old_tangent D.t₀ ht)
  rw [htime,hUnit] at h
  change (1:ℝ) ≤ D.s₀*norm3 (R 0) (R 1) (R 2) at h
  have hErr : norm3 (R 0) (R 1) (R 2-1) ≤ 1/2 :=
    (D.initial_ray_error ξ).trans D.error_le_half
  have hDiff : |R 2| ≤ |R 2-1|+1 := by
    calc
      _ = |(R 2-1)+1| := by rw [sub_add_cancel]
      _ ≤ _ := by simpa only [abs_one] using abs_add_le (R 2-1) (1:ℝ)
  have hR : norm3 (R 0) (R 1) (R 2) ≤ 2 := by
    unfold norm3 at hErr ⊢
    linarith only [hErr,hDiff]
  have hProd := h.trans (mul_le_mul_of_nonneg_left hR D.ray_scale_pos.le)
  linarith only [hProd]

end ChaplyginBlowup.Ray
