import ChaplyginBlowup.ManuscriptNewtonFirstOrderEnvelopeVariation

/-! The actual state and its first derivatives also bound the
coefficient at the origin of the radial profile. -/

noncomputable section

open Finset
namespace ChaplyginBlowup.Acoustic

theorem newtonFirstOrderCoefficients_le_of_state_and_derivatives
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {z : SpaceTime} {d V M : ℝ}
    (hd : 0 < d) (hc : DifferentiableAt ℝ c z) (hv : DifferentiableAt ℝ v z)
    (hLower : d ≤ c z) (hV : ‖v z‖ ≤ V) (hCM : |c z-d| ≤ M) (hVM : ‖v z‖ ≤ M)
    (hC : ‖fderiv ℝ c z‖ ≤ M) (hJ : ‖fderiv ℝ v z‖ ≤ M) (i : Fin 6) :
    newtonFirstOrderCoefficients c v z i ≤ (5+(1+V)/d)*M := by
  let c₀ : SpaceTime → ℝ := fun _ => d
  let v₀ : SpaceTime → Space := 0
  let s (y : SpaceTime) := c y-d
  have hM : 0 ≤ M := (norm_nonneg _).trans hVM
  have hV₀ : 0 ≤ V := (norm_nonneg _).trans hV
  have hc₀ : DifferentiableAt ℝ c₀ z := differentiableAt_const d
  have hv₀ : DifferentiableAt ℝ v₀ z := differentiableAt_const 0
  have hsc : c₀+s = c := by
    funext y
    change d+(c y-d) = c y
    ring
  have hvv : v₀+v = v := zero_add _
  have hχ : conjugatingWeight 0 1 z.2 = 1 := by simp [conjugatingWeight]
  have hC₀ : ‖fderiv ℝ c₀ z‖ ≤ 0 := by simp [c₀]
  have hS : ‖fderiv ℝ s z‖ ≤ M := by simpa only [s,fderiv_sub_const] using hC
  have h := weighted_newtonFirstOrderCoefficients_add_sub_le
    (c := c₀) (s := s) (v := v₀) (w := v) (a := 0) (R := 1) hc₀
    (hc.sub hc₀) hv₀ hv hd (show d ≤ c₀ z from le_rfl) (by rwa [hsc])
    (by simpa only [v₀,Pi.zero_apply,norm_zero] using hV₀)
    (by rwa [hvv]) hC₀ hM
  rw [hχ] at h
  have hBound := h (by simpa only [one_mul] using hCM) (by simpa only [one_mul] using hVM)
    (by simpa only [one_mul] using hS) (by simpa only [one_mul] using hJ)
  have hZero : newtonFirstOrderCoefficients c₀ v₀ z = 0 := by
    have hG := relativeMassResidual_inv_sound_of_ne_zero (v := v₀) (c := c₀) (z := z) hd.ne'
    have hG₀ : relativeMassResidual (fun y => (c₀ y)⁻¹) v₀ z = 0 := by
      rw [hG]
      simp [spatialDivergence,divergence,materialDerivative,c₀,v₀]
    funext j
    fin_cases j <;> simp [newtonFirstOrderCoefficients,hG₀,timePartial,velocityJacobian,c₀,v₀]
  rw [hsc,hvv,hZero,sub_zero,one_mul] at hBound
  simp only [add_zero,zero_mul,zero_div] at hBound
  let Q := newtonFirstOrderCoefficients c v z
  have hPoint : ‖Q i‖ ≤ ‖Q‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mp le_rfl i
  exact ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hPoint)).trans hBound

end ChaplyginBlowup.Acoustic
