import ChaplyginBlowup.OpenAIGeometry.Assembly

/-! Combine the exact history and forward amplitude on the same trajectory.
The history uses its fixed trace bound and the lower target amplification. -/

noncomputable section

open Set

namespace EulerPacketMovingFrame

/-- The old window and the short early forward window are paid before
using the uniform size bound on the remaining forward window. -/
theorem PhysicalGeometryConclusion.full_size_le_of_history
    {α : Type*} {D : PhysicalGeometryData α} {F F₁ Z Z₁ : ℝ → ℝ}
    (geom : PhysicalGeometryConclusion D F F₁ Z Z₁)
    {L : ℝ} (hL : 0 ≤ L)
    (history : ∀ ξ t, t ∈ Icc 0 D.t₀ → ‖D.r ξ t‖*‖D.w ξ t‖ ≤ L*D.s₀)
    (hHistory : 4*D.Θ*L*Real.exp (-(1/(4*D.σ))) ≤ 1)
    (hEarly : 8232*Real.exp 9*D.Θ^5*Real.exp (-(1/(4*D.σ))) ≤ 1) :
    ∀ ξ t, t ∈ Icc 0 (D.time D.H) →
      ‖D.r ξ t‖*‖D.w ξ t‖ ≤ (64*Real.exp 6+1)*D.targetSize := by
  have hp := geom.target_positive.le
  have c₁ : 1 ≤ 64*Real.exp 6+1 := le_add_of_nonneg_left (by positivity)
  have c₂ : 64*Real.exp 6 ≤ 64*Real.exp 6+1 := le_add_of_nonneg_right zero_le_one
  intro ξ t ht
  by_cases hOld : t ≤ D.t₀
  · let g := 1/(4*D.σ)
    have normalize : Real.exp (-g)*Real.exp g = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    have scale := mul_le_mul_of_nonneg_left geom.target_growth (mul_nonneg hL (Real.exp_nonneg (-g)))
    change (L*Real.exp (-g))*(D.s₀*Real.exp g) ≤ (L*Real.exp (-g))*(4*D.Θ*D.targetSize) at scale
    calc
      _ ≤ L*D.s₀ := history ξ t ⟨ht.1,hOld⟩
      _ = (L*Real.exp (-g))*(D.s₀*Real.exp g) := by
        rw [show (L*Real.exp (-g))*(D.s₀*Real.exp g) = L*D.s₀*(Real.exp (-g)*Real.exp g) by ring,
          normalize,mul_one]
      _ ≤ (L*Real.exp (-g))*(4*D.Θ*D.targetSize) := scale
      _ = (4*D.Θ*L*Real.exp (-g))*D.targetSize := by ring
      _ ≤ (64*Real.exp 6+1)*D.targetSize := mul_le_mul_of_nonneg_right (hHistory.trans c₁) hp
  · let τ := scaledTime D.t₀ D.a D.ε t
    have hτ : τ ∈ Icc 0 D.H := scaledTime_mem D.a_pos D.epsilon_pos ⟨(lt_of_not_ge hOld).le,ht.2⟩
    have hClock : D.time τ = t := physicalTime_scaledTime D.a_pos.ne' D.epsilon_pos.ne'
    have hSize : D.size ξ τ = ‖D.r ξ t‖*‖D.w ξ t‖ := by rw [PhysicalGeometryData.size,hClock]
    rw [← hSize]
    by_cases hLate : 1 ≤ τ
    · exact (geom.horizon_size ξ τ ⟨hLate,hτ.2⟩).trans (mul_le_mul_of_nonneg_right c₂ hp)
    · have b := (div_le_iff₀ geom.target_positive).mp (geom.early_size ξ τ ⟨hτ.1,(lt_of_not_ge hLate).le⟩)
      exact b.trans (mul_le_mul_of_nonneg_right (hEarly.trans c₁) hp)

end EulerPacketMovingFrame
