import ChaplyginBlowup.OpenAIGeometry.Assembly
import ChaplyginBlowup.AngleEstimate
import ChaplyginBlowup.OuterCurvatureBudget

/-! The actual normalized ray gives the two bounds on the leading fast
term used in Proposition 5.6. The absolute shear and the signed Hessian
use the same amplitude and particle time. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic EulerPacketMovingFrame

set_option maxHeartbeats 12000000 in
theorem physicalGeometry_first_packet_signed_bounds
    {ι : Type*} {D : PhysicalGeometryData ι} {F F₁ Z Z₁ : ℝ → ℝ}
    (geom : PhysicalGeometryConclusion D F F₁ Z Z₁) (ξ : ι)
    {t μ ℓ χ B : ℝ} (ht : t ∈ Icc D.t₀ (D.time D.H))
    (hμ : 0 ≤ μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hRadius : D.δ = ℓ)
    (hχ : χ ∈ Icc 0 1) (hM : ‖D.M ξ t‖ ≤ B) (hr : D.r ξ t ≠ 0) (β : ℝ) :
    let d := 8232*Real.exp 9*D.Θ^5*Real.exp (-(1/(4*D.σ)))
    let A := 64*Real.exp 6
    let r := D.r ξ t
    let u := D.w ξ t
    let s := deriv (Angle.profile ℓ) β
    let a := μ*D.amplitude*χ
    d ≤ 1 →
    |s| * ‖a • u‖ * ‖r‖ ≤ (A+1)*μ*D.hchild ∧
    ∀ q : Space, ⟪leadingPacketEnthalpyHessian r a ((μ*⟪r,D.M ξ t u⟫_ℝ)*s) q,q⟫_ℝ ≤
      (2*μ^2*D.hchild*B*(ℓ*A+d))*‖q‖^2 := by
  intro d A r u s a hEarly
  let τ := scaledTime D.t₀ D.a D.ε t
  have hτ : τ ∈ Icc 0 D.H := scaledTime_mem D.a_pos D.epsilon_pos ht
  have hClock : D.time τ = t := by
    change D.t₀+(D.ε/D.a)*((D.a/D.ε)*(t-D.t₀)) = t
    field_simp [D.epsilon_pos.ne',D.a_pos.ne'] <;> ring
  have hSize : D.size ξ τ = ‖r‖*‖u‖ := by
    unfold PhysicalGeometryData.size
    rw [hClock]
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hd : 0 ≤ d := by dsimp only [d]; positivity [D.Theta_pos]
  have hBase : 0 ≤ ℓ*D.hchild := mul_nonneg hℓ.le D.child_nonneg
  have hNorm (k : ℝ) : D.amplitude*(k*D.targetSize) = ℓ*D.hchild*k := by
    rw [mul_left_comm D.amplitude,geom.amplitude_normalization,hRadius]
    exact mul_comm _ _
  have hWindow : (0 ≤ ⟪r,D.M ξ t u⟫_ℝ ∧ D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*A) ∨
      D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*d := by
    by_cases h : 1 ≤ τ
    · have hv := (geom.positive_pressure ξ τ ⟨h,hτ.2⟩).le
      rw [hClock] at hv
      refine Or.inl ⟨hv,?_⟩
      rw [mul_assoc,← hSize]
      exact (mul_le_mul_of_nonneg_left (geom.horizon_size ξ τ ⟨h,hτ.2⟩)
        geom.amplitude_nonneg).trans_eq (hNorm A)
    · have hv := (div_le_iff₀ geom.target_positive).mp
        (geom.early_size ξ τ ⟨hτ.1,(lt_of_not_ge h).le⟩)
      refine Or.inr ?_
      rw [mul_assoc,← hSize]
      exact (mul_le_mul_of_nonneg_left hv geom.amplitude_nonneg).trans_eq (hNorm d)
  have hslope := Angle.slope_bounds hℓ hℓ₁ β
  have hs : s = Angle.slope ℓ β := congrFun (Angle.deriv_profile hℓ hℓ₁) β
  have hNeg : -s ≤ 1 := by rw [hs]; linarith only [hslope.1]
  have hAbs : |s| ≤ ℓ⁻¹ := by
    rw [hs]
    exact abs_le.mpr ⟨(neg_le_neg ((one_le_inv₀ hℓ).mpr hℓ₁)).trans hslope.1,hslope.2⟩
  have hAmax : D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*(A+1) := by
    rcases hWindow with ⟨_,h⟩ | h
    · exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hBase)
    · exact h.trans (mul_le_mul_of_nonneg_left (hEarly.trans (le_add_of_nonneg_left hA)) hBase)
  have hα : 0 ≤ μ*D.amplitude := mul_nonneg hμ geom.amplitude_nonneg
  have hCut : ‖a • u‖ ≤ μ*D.amplitude*‖u‖ := by
    rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hα hχ.1)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα hχ.2) (norm_nonneg _)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ ℓ⁻¹*(μ*D.amplitude*‖u‖)*‖r‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hAbs hCut (norm_nonneg _) (inv_nonneg.mpr hℓ.le))
          (norm_nonneg _)
      _ = ℓ⁻¹*μ*(D.amplitude*‖r‖*‖u‖) := by ring
      _ ≤ ℓ⁻¹*μ*(ℓ*D.hchild*(A+1)) :=
        mul_le_mul_of_nonneg_left hAmax (mul_nonneg (inv_nonneg.mpr hℓ.le) hμ)
      _ = _ := by field_simp [hℓ.ne'] <;> ring
  · intro q
    have heq : leadingPacketEnthalpyHessian r a ((μ*⟪r,D.M ξ t u⟫_ℝ)*s) =
        leadingPacketEnthalpyHessian r (μ^2*D.amplitude*χ) (⟪r,D.M ξ t u⟫_ℝ*s) := by
      unfold leadingPacketEnthalpyHessian
      congr 1
      dsimp only [a]
      ring
    rw [heq]
    have hWindow' : (0 ≤ ⟪r,D.M ξ t u⟫_ℝ ∧ -s ≤ 1 ∧
        D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*A) ∨
        (|s| ≤ 1/ℓ ∧ D.amplitude*‖r‖*‖u‖ ≤ ℓ*D.hchild*d) := by
      rcases hWindow with ⟨hSign,h⟩ | h
      · exact Or.inl ⟨hSign,hNeg,h⟩
      · exact Or.inr ⟨by simpa only [one_div] using hAbs,h⟩
    simpa only [mul_one] using leadingPacket_hessian_upper_of_ray_windows (μ := μ)
      hr (D.M ξ t) geom.amplitude_nonneg hχ hℓ D.child_nonneg hM zero_le_one hA hd hWindow' q

end ChaplyginBlowup.Seed
