import ChaplyginBlowup.OpenAIGeometry.Assembly

/-! The next moving frame and its shear are read from the same physical
ray and amplitude used in the target-time comparison. -/

noncomputable section

open Set
open EulerPacketMovingFrame EulerPacketNormalizedPrimary EulerPacketRay
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

/-- The packet's actual normalized directions solve the next frame
equations over the full remaining interval. Its actual ray-amplitude
product gives the shear with prescribed value at the target time. -/
theorem PhysicalGeometryConclusion.next_frame_on_targetInterval
    {Label : Type*} {D : PhysicalGeometryData Label} {F F₁ Z Z₁ : ℝ → ℝ}
    (hg : PhysicalGeometryConclusion D F F₁ Z Z₁) {A : ℝ} (hA : 0 < A) :
    let m := D.r D.center
    let u := D.w D.center
    let B := D.M D.center
    let p (t : ℝ) := unit (m t)
    let q (t : ℝ) := unit (u t)
    let h := primaryShear (A/D.targetSize) m u
    let I := Icc D.targetTime (D.time D.H)
    h D.targetTime = A ∧
      (∀ t ∈ I, ‖p t‖ = 1 ∧ ‖q t‖ = 1 ∧ ⟪p t,q t⟫ = 0 ∧ 0 < h t ∧
        HasDerivWithinAt p (rayRate (B t) (p t)) I t ∧
        HasDerivWithinAt q (velocityRate (B t) (p t) (q t)) I t ∧
        HasDerivWithinAt h (-(⟪p t,B t (p t)⟫+⟪q t,B t (q t)⟫)*h t) I t) ∧
      D.nextCoupling = ⟪p D.targetTime,B D.targetTime (q D.targetTime)⟫ ∧
      D.nextTilt = ⟪EulerPacketCrossProduct.cross (p D.targetTime) (q D.targetTime),
        B D.targetTime (q D.targetTime)⟫/D.nextCoupling := by
  intro m u B p q h I
  have hStart : D.t₀ ≤ D.targetTime :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg D.epsilon_pos.le D.a_pos.le) D.target_pos.le)
  have hTime {t : ℝ} (ht : t ∈ I) :
      ∃ τ ∈ Icc D.target D.H, D.time τ = t := by
    let τ := scaledTime D.t₀ D.a D.ε t
    have hUpper := scaledTime_mem D.a_pos D.epsilon_pos
      (show t ∈ Icc D.t₀ (D.time D.H) from ⟨hStart.trans ht.1,ht.2⟩)
    have hLower := (scaledTime_strictMono (t₀ := D.t₀) D.a_pos D.epsilon_pos).monotone ht.1
    change scaledTime D.t₀ D.a D.ε (physicalTime D.t₀ D.a D.ε D.target) ≤ τ at hLower
    rw [scaledTime_physicalTime D.a_pos.ne' D.epsilon_pos.ne'] at hLower
    exact ⟨τ,⟨hLower,hUpper.2⟩,physicalTime_scaledTime D.a_pos.ne' D.epsilon_pos.ne'⟩
  have hSubset : I ⊆ D.S := by
    intro t ht
    obtain ⟨τ,hτ,rfl⟩ := hTime ht
    exact D.time_mem ⟨D.target_pos.le.trans hτ.1,hτ.2⟩
  refine ⟨?_,?_,rfl,rfl⟩
  · change (A/D.targetSize)*D.targetSize = A
    exact div_mul_cancel₀ _ hg.target_positive.ne'
  · intro t ht
    obtain ⟨τ,hτ,rfl⟩ := hTime ht
    have hτ₀ : τ ∈ Icc 0 D.H := ⟨D.target_pos.le.trans hτ.1,hτ.2⟩
    have hSign : 0 < ⟪m (D.time τ),B (D.time τ) (u (D.time τ))⟫ :=
      hg.positive_pressure D.center τ ⟨D.target_one.trans hτ.1,hτ.2⟩
    have hm : m (D.time τ) ≠ 0 := by
      intro hz
      rw [hz,inner_zero_left] at hSign
      exact (lt_irrefl 0) hSign
    have hu : u (D.time τ) ≠ 0 := by
      intro hz
      rw [hz,map_zero,inner_zero_right] at hSign
      exact (lt_irrefl 0) hSign
    have hmu : ⟪m (D.time τ),u (D.time τ)⟫ = 0 :=
      (hg.ray_control D.center τ hτ₀).2.2
    have hmD := (D.ray_equation D.center _ (D.time_mem hτ₀)).mono hSubset
    have huD := (D.velocity_equation D.center _ (D.time_mem hτ₀)).mono hSubset
    refine ⟨unit_norm hm,unit_norm hu,unit_inner_zero hmu,?_,
      normalized_ray_hasDerivWithinAt _ hmD hm,
      normalized_velocity_hasDerivWithinAt _ huD hu hmu,?_⟩
    · exact mul_pos (div_pos hA hg.target_positive)
        (mul_pos (norm_pos_iff.mpr hm) (norm_pos_iff.mpr hu))
    · simpa only [frameMatrix,frame,Matrix.cons_val_zero,Matrix.cons_val_one] using
        primaryShear_hasDerivWithinAt (B (D.time τ)) (A/D.targetSize) hmD huD hm hu hmu

end ChaplyginBlowup.Ray
