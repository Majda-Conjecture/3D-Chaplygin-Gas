import ChaplyginBlowup.SeedFirstAcousticClosedReadout

/-! The actual second longitudinal profile starts from the given
linear core of the base velocity. Its scalar component has an exact
quadratic Mach factor. -/

noncomputable section

open Set Filter InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace ChaplyginBlowup.Seed

open Acoustic Angle

set_option maxHeartbeats 13500000 in
theorem seedSecondProfile_initialSound_eq {X μ : ℝ} (hX : 2 ≤ X)
    {w : Flow} (hv : w.v 0 = μ • seedBaseField X) (hρ : w.ρ 0 = (fun _ => 1))
    {m a : SpaceTime → Space} {P₂ : SoundProfile}
    (hm : ∀ x, m (0,x) = axis 0)
    (ha : ∀ x, a (0,x) = (μ*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x)) • axis 1)
    (hP₂ : ∀ x θ, (P₂ ((0,x),θ)).snd =
      (2*⟪m (0,x),fderiv ℝ (w.v 0) x (a (0,x))⟫_ℝ/
        ((w.ρ 0 x)⁻¹*‖m (0,x)‖^2))*
          normalizedPrimitive Angle.period (Angle.profile (angularWidth X)) θ) :
    ∀ x θ, (P₂ ((0,x),θ)).snd =
      (2*μ^2*(X^10)⁻¹*SpatialCutoff.χ₀ (X^1000 • x))*
        normalizedPrimitive Angle.period (Angle.profile (angularWidth X)) θ := by
  intro x θ
  let χ := SpatialCutoff.χ₀ (X^1000 • x)
  have hμX : (1:ℝ) ≤ X^1000 := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX)
  have haxis : ‖axis (0:Fin 3)‖ = 1 := by simp [axis,PiLp.norm_single]
  rw [hP₂ x θ,hm x,hρ,haxis,inv_one,one_pow,mul_one,div_one,ha x]
  by_cases hχ : χ = 0
  · simpa only [χ] using (show
      2*⟪axis 0,fderiv ℝ (w.v 0) x ((μ*(X^10)⁻¹*χ) • axis 1)⟫_ℝ *
          normalizedPrimitive Angle.period (Angle.profile (angularWidth X)) θ =
        (2*μ^2*(X^10)⁻¹*χ)*normalizedPrimitive Angle.period (Angle.profile (angularWidth X)) θ by
          simp only [hχ,mul_zero,zero_smul,map_zero,inner_zero_right,zero_mul])
  have hBall := SpatialCutoff.cutoff_support (subset_tsupport SpatialCutoff.χ₀
    (show X^1000 • x ∈ Function.support SpatialCutoff.χ₀ from hχ))
  have hNorm : ‖X^1000 • x‖ < 1/2 := by
    simpa only [Metric.mem_ball,dist_zero_right] using hBall
  have hx : ‖x‖ < 1 := by
    have h := le_mul_of_one_le_left (norm_nonneg x) hμX
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hμX)] at hNorm
    linarith only [h,hNorm]
  let M : Space →L[ℝ] Space := μ • baseMatrix X
  have hV : w.v 0 =ᶠ[𝓝 x] (M : Space → Space) := by
    apply Filter.mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
    intro y hy
    have hyCore : seedBaseCutoff =ᶠ[𝓝 y] (1 : Space → ℝ) := by
      refine Filter.mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hy) ?_
      intro a ha
      exact seedBaseCutoff_one ha.le
    have hl : seedBaseField X y = baseMatrix X y :=
      VectorPotential.localized_eq_linear hyCore (base_trace X)
    rw [hv]
    change μ • seedBaseField X y = μ • baseMatrix X y
    rw [hl]
  have hD : fderiv ℝ (w.v 0) x = M := hV.fderiv_eq.trans M.fderiv
  rw [hD,show M = μ • baseMatrix X from rfl,smul_apply,map_smul,real_inner_smul_right,real_inner_smul_right]
  have hCoeff : ⟪axis (0:Fin 3),baseMatrix X (axis 1)⟫_ℝ = 1 := by
    simp [base_apply,axis,EuclideanSpace.inner_single_left]
  rw [hCoeff]
  ring

end ChaplyginBlowup.Seed
