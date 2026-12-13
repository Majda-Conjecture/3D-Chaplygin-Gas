import ChaplyginBlowup.OuterRayRenewalAtPhysicalTarget
import ChaplyginBlowup.RayGeometryInitial
import ChaplyginBlowup.RayGeometryScales
import ChaplyginBlowup.RayOldFrameLift

/-! Apply the finite-dimensional geometry estimate on the physical
Chaplygin slab. The rescaled horizon corresponds exactly to the endpoint
of the physical time interval. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open EulerPacketMovingFrame EulerPacketRay EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

private theorem stage_error_budget_sixty {ε G d H Θ : ℝ} (hε : 0 < ε)
    (hd : 0 ≤ d) (hH : 1 ≤ H) (hΘ : H ≤ Θ)
    (hSmall : (256*(1000000*neighborStabilityConstant))*(ε*Θ*G^2+d)*Θ^60 ≤ 1) :
    1000000*neighborStabilityConstant*(16*(ε*H*(4*G)^2+d))*H^60 ≤ 1 ∧
    (256*(1000000*neighborStabilityConstant))*(ε*H*G^2+d)*H^40 ≤ 1 := by
  let K := 1000000*neighborStabilityConstant
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge)
  have hH₀ : 0 ≤ H := zero_le_one.trans hH
  have hΘ₁ : 1 ≤ Θ := hH.trans hΘ
  have hPower := pow_le_pow_left₀ hH₀ hΘ 60
  have hE : ε*H*G^2+d ≤ ε*Θ*G^2+d :=
    add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΘ hε.le) (sq_nonneg _)) le_rfl
  have hE₀ : 0 ≤ ε*Θ*G^2+d :=
    add_nonneg (mul_nonneg (mul_nonneg hε.le (zero_le_one.trans hΘ₁)) (sq_nonneg _)) hd
  have hSmall' : (256*K)*(ε*H*G^2+d)*H^60 ≤ 1 := by
    calc
      _ ≤ (256*K)*(ε*Θ*G^2+d)*Θ^60 := mul_le_mul
        (mul_le_mul_of_nonneg_left hE (mul_nonneg (by norm_num) hK))
        hPower (pow_nonneg hH₀ _) (mul_nonneg (mul_nonneg (by norm_num) hK) hE₀)
      _ ≤ 1 := hSmall
  refine ⟨?_,?_⟩
  swap
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by decide : 40 ≤ 60))
      (mul_nonneg (mul_nonneg (by norm_num) hK)
        (add_nonneg (mul_nonneg (mul_nonneg hε.le hH₀) (sq_nonneg _)) hd))).trans hSmall'
  change K*(16*(ε*H*(4*G)^2+d))*H^60 ≤ 1
  have h := mul_nonneg (mul_nonneg hK hd) (pow_nonneg hH₀ 60)
  nlinarith only [hSmall',h]

set_option maxHeartbeats 16000000 in
theorem exists_stage_geometry_with_frame_renewal_budget {Label : Type*} (center : Label)
    (B B₁ : ℝ → Space →L[ℝ] Space) (M E : Label → ℝ → Space →L[ℝ] Space)
    (p q : ℝ → Space) (h : ℝ → ℝ) (r w : Label → ℝ → Space) (u₀ : Space)
    {t₀ S a ε β x Θ G d h₀ s₀ ν A : ℝ}
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1/16) (hx : 2 ≤ x)
    (hΘ : 2+(Real.sqrt β)⁻¹+x/Real.sqrt β ≤ Θ)
    (hS : t₀+(ε/a)*(x/Real.sqrt β) ≤ S)
    (hShort : S ≤ t₀+(ε/a)*(x/Real.sqrt β)+(ε/a)*Θ⁻¹^60)
    (hG : 1 ≤ G) (hd : 0 ≤ d) (hh₀ : 0 < h₀) (hs₀ : 0 < s₀) (hν : 0 ≤ ν) (hA : 0 ≤ A)
    (hSmall : (256*(1000000*neighborStabilityConstant))*(ε*Θ*G^2+d)*Θ^60 ≤ 1)
    (hB : ∀ t ∈ Icc t₀ S, HasDerivWithinAt B (B₁ t) (Icc t₀ S) t)
    (hB₀ : ∀ t ∈ Icc t₀ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ Icc t₀ S, ‖B₁ t‖ ≤ G^2)
    (hM : ∀ ξ, ContinuousOn (M ξ) (Icc t₀ S))
    (hE : ∀ ξ t, t ∈ Icc t₀ S → ‖E ξ t‖ ≤ d)
    (hpN : ∀ t ∈ Icc t₀ S, ‖p t‖ = 1) (hqN : ∀ t ∈ Icc t₀ S, ‖q t‖ = 1)
    (hpq : ∀ t ∈ Icc t₀ S, ⟪p t,q t⟫_ℝ = 0)
    (hp : ∀ t ∈ Icc t₀ S, HasDerivWithinAt p
      (-(B t).adjoint (p t)+⟪p t,B t (p t)⟫_ℝ • p t) (Icc t₀ S) t)
    (hq : ∀ t ∈ Icc t₀ S, HasDerivWithinAt q
      (-(B t) (q t)+(2*⟪p t,B t (q t)⟫_ℝ) • p t+⟪q t,B t (q t)⟫_ℝ • q t) (Icc t₀ S) t)
    (hh : ∀ t ∈ Icc t₀ S, HasDerivWithinAt h
      ((-⟪p t,B t (p t)⟫_ℝ-⟪q t,B t (q t)⟫_ℝ)*h t) (Icc t₀ S) t)
    (hShear : ∀ ξ t, t ∈ Icc t₀ S → M ξ t = B t+h t • rankOne ℝ (q t) (p t)+E ξ t)
    (hCoupling : ⟪p t₀,B t₀ (q t₀)⟫_ℝ = a)
    (hTilt : ⟪EulerPacketCrossProduct.cross (p t₀) (q t₀),B t₀ (q t₀)⟫_ℝ = a*β)
    (hHeight : h t₀ = h₀) (hScale : h₀ = a/ε^2)
    (hr : ∀ ξ t, t ∈ Icc t₀ S → HasDerivWithinAt (r ξ) (-(M ξ t).adjoint (r ξ t)) (Icc t₀ S) t)
    (hw : ∀ ξ t, t ∈ Icc t₀ S →
      HasDerivWithinAt (w ξ) (amplitudeRhs (M ξ t) (r ξ t) (w ξ t)) (Icc t₀ S) t)
    (hrw : ∀ ξ, ⟪r ξ t₀,w ξ t₀⟫_ℝ = 0)
    (hU₁ : ⟪q t₀,u₀⟫_ℝ = 1) (hU₀ : ⟪p t₀,u₀⟫_ℝ ≤ 0)
    (hrNear : ∀ ξ, 3*‖r ξ t₀-s₀ • EulerPacketCrossProduct.cross (p t₀) (q t₀)‖/(s₀*ε) ≤ d)
    (hwNear : ∀ ξ, 2*‖w ξ t₀-u₀‖/ε ≤ d) :
    ∃ D : PhysicalGeometryData Label,
      D.center = center ∧ D.M = M ∧ D.r = r ∧ D.w = w ∧ D.t₀ = t₀ ∧ D.S = Icc t₀ S ∧
      D.targetTime = t₀+(ε/a)*(x/Real.sqrt β) ∧ D.time D.H = S ∧
      D.δ = ν ∧ D.hchild = A ∧ D.σ = Real.sqrt β ∧ D.ε = ε ∧ D.y = x⁻¹ ∧ D.Θ ≤ Θ ∧
      D.a = a ∧ D.G = G ∧ D.d = d ∧
      1000000*neighborStabilityConstant*D.error*D.Θ^60 ≤ 1 ∧
      ∃ F F₁ Z Z₁, PhysicalGeometryConclusion D F F₁ Z Z₁ := by
  have ha₀ : 0 < a := by linarith only [ha]
  obtain ⟨hσ,hσ₁,hy,hy₁,hTar₁,hTarH,hHΘ,hWidth,hMap⟩ :=
    geometry_horizon_bounds ha₀ hε hβ hβ₁ hx hΘ hS hShort
  let σ := Real.sqrt β
  let H := (S-t₀)/(ε/a)
  let J := Icc t₀ S
  have hb : 0 < ε/a := div_pos hε ha₀
  have hH₁ : 1 ≤ H := hTar₁.trans hTarH
  have ht₀ : t₀ ∈ J := by
    have h0 : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,zero_le_one.trans hH₁⟩
    simpa only [mul_zero,add_zero] using hMap h0
  have hBC : ContinuousOn B J := fun t ht => (hB t ht).continuousWithinAt
  obtain ⟨m,v,hMV,hUnits,hProd,hm,hv⟩ :=
    exists_ray_amplitude_of_unit_frame ht₀.2 hh₀ B p q h hBC hHeight hpN hqN hpq hp hq hh
  have hUnitM (t : ℝ) (ht : t ∈ J) : unit (m t) = p t := (hUnits t ht).1
  have hUnitV (t : ℝ) (ht : t ∈ J) : unit (v t) = q t := (hUnits t ht).2
  have hFrame : normalizedFrame m v t₀ = frame (p t₀) (q t₀) := by
    unfold normalizedFrame
    rw [hUnitM _ ht₀,hUnitV _ ht₀]
  have hProd' (t : ℝ) (ht : t ∈ J) : primaryShear h₀ m v t = h t := (hProd t ht).symm
  have hSmall' := stage_error_budget_sixty hε hd hH₁ hHΘ hSmall
  have hC : 256 ≤ (256*(1000000*neighborStabilityConstant)) := by
    nlinarith only [neighborStabilityConstant_ge]
  have hComp := geometry_compression_guard ha hε hG hd hH₁ hTarH hC hSmall'.2
  let lam := -(⟪p t₀,u₀⟫_ℝ/ε)
  have hErr : d ≤ 16*(ε*H*(4*G)^2+d) := by
    have h₁ := mul_nonneg (mul_nonneg hε.le (zero_le_one.trans hH₁)) (sq_nonneg (4*G))
    linarith only [h₁,hd]
  let D : PhysicalGeometryData Label := {
    center := center, B := B, B₁ := B₁, M := M, E := E, m := m, v := v, r := r, w := w,
    c := h₀, s₀ := s₀, t₀ := t₀, a := a, ε := ε, σ := σ, y := x⁻¹, Θ := H, H := H,
    G := G, d := d, lam := lam, δ := ν, hchild := A, S := J,
    sigma_pos := hσ, sigma_small := hσ₁, y_pos := hy, y_small := hy₁,
    target_le_horizon := by simpa only [inv_inv] using hTarH,
    horizon_le_Theta := le_rfl,
    short_extension := by simpa only [inv_inv] using hWidth,
    a_lower := ha, epsilon_pos := hε, Theta_lower := hH₁, G_lower := hG, d_nonneg := hd,
    ray_scale_pos := hs₀, slope_nonneg := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hU₀ hε.le),
    delta_nonneg := hν, child_nonneg := hA, small := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH₁ (by decide : 40 ≤ 60))
      (mul_nonneg (mul_nonneg (by norm_num) ((by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge))
        (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg hε.le (zero_le_one.trans hH₁))
          (sq_nonneg _)) hd)))).trans hSmall'.1,
    compression_guard := by simpa only [inv_inv] using hComp,
    time_maps := hMap,
    M_continuous := hM, B_derivative := hB, old_ray_equation := hm, old_velocity_equation := hv,
    ray_equation := hr, velocity_equation := hw,
    old_ray_nonzero := fun t ht => (hMV t ht).1,
    old_velocity_nonzero := fun t ht => (hMV t ht).2.1,
    old_tangent := fun t ht => (hMV t ht).2.2,
    initial_tangent := hrw, B_bound := hB₀, B_derivative_bound := hB₁, E_bound := hE,
    parent_decomposition := fun ξ t ht => by
      rw [hUnitV t ht,hUnitM t ht,hProd' t ht]
      exact hShear ξ t ht,
    initial_coupling := by
      simp only [rescaledFrame,physicalTime,mul_zero,add_zero,hUnitM _ ht₀,hUnitV _ ht₀,
        frameMatrix,frame,Matrix.cons_val_zero,Matrix.cons_val_one]
      exact hCoupling,
    initial_tilt := by
      simp only [rescaledFrame,physicalTime,mul_zero,add_zero,hUnitM _ ht₀,hUnitV _ ht₀,frameMatrix,frame]
      change ⟪EulerPacketCrossProduct.cross (p t₀) (q t₀),B t₀ (q t₀)⟫_ℝ = a*(Real.sqrt β)^2
      simpa only [Real.sq_sqrt hβ.le] using hTilt,
    initial_shear := by
      simpa only [rescaledShear,physicalTime,mul_zero,add_zero,hProd' t₀ ht₀,hHeight] using hScale,
    initial_ray_error := fun ξ => by
      have he := geometry_initial_ray_error m v (r ξ) (a := a) hs₀ hε hε₁ (hMV _ ht₀).1
        (hMV _ ht₀).2.1 (hMV _ ht₀).2.2
        (le_rfl (a := ‖r ξ t₀-s₀ • normalizedFrame m v t₀ 2‖))
      apply he.trans
      apply le_trans _ hErr
      rw [hFrame]
      exact hrNear ξ,
    initial_velocity_error := fun ξ => by
      have hOne : ⟪normalizedFrame m v t₀ 1,u₀⟫_ℝ = 1 := by rw [hFrame]; exact hU₁
      have he := geometry_initial_velocity_error m v (w ξ) u₀ (a := a) hε hε₁
        (hMV _ ht₀).1 (hMV _ ht₀).2.1 (hMV _ ht₀).2.2 hOne (le_rfl (a := ‖w ξ t₀-u₀‖))
      change |scaledVelocity m v (w ξ) t₀ a ε 0 1-1|+
        |scaledVelocity m v (w ξ) t₀ a ε 0 0+lam| ≤ _
      dsimp only at he
      rw [hFrame] at he
      exact he.trans ((hwNear ξ).trans hErr) }
  refine ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,hHΘ,rfl,rfl,rfl,hSmall'.1,D.exists_geometry⟩
  · change t₀+(ε/a)*((x⁻¹)⁻¹/Real.sqrt β) = _
    rw [inv_inv]
  · change t₀+(ε/a)*((S-t₀)/(ε/a)) = S
    rw [mul_comm (ε/a),div_mul_cancel₀ _ hb.ne']
    ring

end ChaplyginBlowup.Ray
