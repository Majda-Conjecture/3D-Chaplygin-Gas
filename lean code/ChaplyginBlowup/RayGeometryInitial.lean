import ChaplyginBlowup.OpenAIGeometry.RescaledSystem

/-! Conversion of physical endpoint differences to the scaled initial
coordinates in the scalar ray comparison. -/

noncomputable section

open EulerSmoothLimit EulerPacketMovingFrame EulerPacketRay EulerPacketNormalizedPrimary
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

set_option maxHeartbeats 11000000 in
theorem geometry_initial_ray_error
    (m v r : ℝ → Space) {s₀ ε t₀ a D : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hm : m t₀ ≠ 0) (hv : v t₀ ≠ 0) (horth : ⟪m t₀,v t₀⟫_ℝ = 0)
    (hD : ‖r t₀-s₀ • normalizedFrame m v t₀ 2‖ ≤ D) :
    norm3 (scaledRay m v r s₀ t₀ a ε 0 0)
      (scaledRay m v r s₀ t₀ a ε 0 1)
      (scaledRay m v r s₀ t₀ a ε 0 2-1) ≤ 3*D/(s₀*ε) := by
  let f := normalizedFrame m v t₀
  have hOrtho : Orthonormal ℝ f :=
    frame_orthonormal _ _ (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero horth)
  have hd (i : Fin 3) : |⟪f i,r t₀⟫_ℝ-⟪f i,s₀ • f 2⟫_ℝ| ≤ D := by
    rw [← inner_sub_right]
    simpa only [hOrtho.norm_eq_one i,one_mul] using
      (abs_real_inner_le_norm (f i) (r t₀-s₀ • f 2)).trans (by
        rw [hOrtho.norm_eq_one i,one_mul]
        exact hD)
  have hi := orthonormal_iff_ite.mp hOrtho
  have h0 : ⟪f 0,s₀ • f 2⟫_ℝ = 0 := by
    rw [real_inner_smul_right,hi,if_neg (by decide : (0:Fin 3) ≠ 2),mul_zero]
  have h1 : ⟪f 1,s₀ • f 2⟫_ℝ = 0 := by
    rw [real_inner_smul_right,hi,if_neg (by decide : (1:Fin 3) ≠ 2),mul_zero]
  have h2 : ⟪f 2,s₀ • f 2⟫_ℝ = s₀ := by rw [real_inner_smul_right,hi,if_pos rfl,mul_one]
  have hDen := mul_pos hs₀ hε
  have hDs : D/s₀ ≤ D/(s₀*ε) :=
    div_le_div_of_nonneg_left ((norm_nonneg _).trans hD) hDen
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε₁ hs₀.le)
  have hD₀ (i : Fin 3) (hi : ⟪f i,s₀ • f 2⟫_ℝ = 0) : |⟪f i,r t₀⟫_ℝ| ≤ D := by
    simpa only [hi,sub_zero] using hd i
  have hr0 : scaledRay m v r s₀ t₀ a ε 0 0 = ⟪f 0,r t₀⟫_ℝ/s₀ := by
    simp [scaledRay,movingRay,physicalTime,rayScale,f]
  have hr1 : scaledRay m v r s₀ t₀ a ε 0 1 = ⟪f 1,r t₀⟫_ℝ/(s₀*ε) := by
    simp [scaledRay,movingRay,physicalTime,rayScale,f]
  have hr2 : scaledRay m v r s₀ t₀ a ε 0 2-1 = (⟪f 2,r t₀⟫_ℝ-s₀)/s₀ := by
    simp only [scaledRay,movingRay,physicalTime,mul_zero,add_zero,rayScale,
      if_neg (by decide : (2:Fin 3) ≠ 1),mul_one,f,sub_div,div_self hs₀.ne']
  simp only [norm3,hr0,hr1,hr2,abs_div,abs_of_pos hs₀,abs_of_pos hDen]
  have hD₂ : |⟪f 2,r t₀⟫_ℝ-s₀| ≤ D := by simpa only [h2] using hd 2
  calc
    _ ≤ D/s₀+D/(s₀*ε)+D/s₀ := add_le_add
      (add_le_add (div_le_div_of_nonneg_right (hD₀ 0 h0) hs₀.le)
        (div_le_div_of_nonneg_right (hD₀ 1 h1) hDen.le))
      (div_le_div_of_nonneg_right hD₂ hs₀.le)
    _ ≤ _ := by rw [mul_div_assoc]; linarith only [hDs]

set_option maxHeartbeats 8000000 in
theorem geometry_initial_velocity_error (m v w : ℝ → Space) (u₀ : Space)
    {ε t₀ a D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hm : m t₀ ≠ 0) (hv : v t₀ ≠ 0) (horth : ⟪m t₀,v t₀⟫_ℝ = 0)
    (hOne : ⟪normalizedFrame m v t₀ 1,u₀⟫_ℝ = 1)
    (hD : ‖w t₀-u₀‖ ≤ D) :
    let lam := -(⟪normalizedFrame m v t₀ 0,u₀⟫_ℝ/ε)
    |scaledVelocity m v w t₀ a ε 0 1-1|+|scaledVelocity m v w t₀ a ε 0 0+lam| ≤ 2*D/ε := by
  intro lam
  let f := normalizedFrame m v t₀
  have hOrtho : Orthonormal ℝ f :=
    frame_orthonormal _ _ (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero horth)
  have hd (i : Fin 3) : |⟪f i,w t₀⟫_ℝ-⟪f i,u₀⟫_ℝ| ≤ D := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm (f i) (w t₀-u₀)).trans (by rw [hOrtho.norm_eq_one i,one_mul]; exact hD)
  have h1 : scaledVelocity m v w t₀ a ε 0 1-1 = ⟪f 1,w t₀⟫_ℝ-⟪f 1,u₀⟫_ℝ := by
    rw [hOne]
    simp [scaledVelocity,movingVelocity,physicalTime,velocityScale,f]
  have h0 : scaledVelocity m v w t₀ a ε 0 0+lam = (⟪f 0,w t₀⟫_ℝ-⟪f 0,u₀⟫_ℝ)/ε := by
    simp only [lam,scaledVelocity,movingVelocity,physicalTime,mul_zero,add_zero,velocityScale]
    norm_num
    rw [← sub_eq_add_neg,sub_div]
  have hDe : D ≤ D/ε := (le_div_iff₀ hε).2
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hε₁ ((norm_nonneg _).trans hD))
  rw [h1,h0,abs_div,abs_of_pos hε]
  calc
    _ ≤ D+D/ε := add_le_add (hd 1) (div_le_div_of_nonneg_right (hd 0) hε.le)
    _ ≤ _ := by rw [mul_div_assoc]; linarith only [hDe]

end ChaplyginBlowup.Ray
