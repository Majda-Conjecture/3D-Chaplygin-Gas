import ChaplyginBlowup.OpenAIGeometry.Comparison
import ChaplyginBlowup.OpenAIGeometry.RescaledSystem
import ChaplyginBlowup.OpenAIGeometry.PrimaryFrame

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketHorizonSize.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The primary size remains controlled on the short interval after target.
The actual scalar ODE gives the needed uniform logarithmic growth bound;
there is no separate post-target growth hypothesis.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketGrowth EulerPacketFrameStability InnerProductSpace

theorem equation30_short_size_comparison {σ s t : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ x, 0 ≤ x → HasDerivAt Z (Z₁ x) x)
    (hfluxZ : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*Z₁ u)
      (2*(1-σ^2*(σ^2*x^2))*Z x) x)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t-s ≤ 1) :
    idealPrimarySize σ Z t ≤ 2*exp 6*idealPrimarySize σ Z s := by
  let W : ℝ → ℝ := fun x => (1+σ^2*x^2)*Z x
  let W₁ : ℝ → ℝ := fun x => (2*σ^2*x)*Z x+(1+σ^2*x^2)*Z₁ x
  have hzpos := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hW (x : ℝ) (hx : 0 ≤ x) : HasDerivAt W (W₁ x) x := by
    convert! (((((hasDerivAt_id x).pow 2).const_mul (σ^2)).const_add 1).mul (hZ x hx)) using 1
    dsimp [W₁]
    ring
  have hWpos (x : ℝ) (hx : 0 ≤ x) : 0 < W x := mul_pos (by positivity) (hzpos x hx)
  have hderivBound (x : ℝ) (hx : 1 ≤ x) : |W₁ x| ≤ 6*W x := by
    have hx0 : 0 ≤ x := by linarith only [hx]
    have hlog := equation30_primary_logderivative_bound hσ hσsmall hZ hfluxZ hZ0 hZ₁0 x hx
    have hzx := hzpos x hx0
    rw [abs_div, abs_of_pos hzx, div_le_iff₀ hzx] at hlog
    have ht := abs_add_le ((2*σ^2*x)*Z x) ((1+σ^2*x^2)*Z₁ x)
    rw [abs_of_nonneg (by positivity : 0 ≤ (2*σ^2*x)*Z x), abs_mul,
      abs_of_pos (by positivity : 0 < 1+σ^2*x^2)] at ht
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1+σ^2*x^2 by positivity)
    have hx2 : x ≤ x^2 := by nlinarith only [hx]
    have hcoef := mul_le_mul_of_nonneg_right hx2 (show 0 ≤ 2*σ^2*Z x by positivity)
    dsimp [W₁, W]
    nlinarith only [ht, hh, hcoef, hzx]
  have hcont : ContinuousOn W (Icc s t) := fun x hx =>
    (hW x (by linarith only [hs, hx.1])).continuousAt.continuousWithinAt
  have hright : ∀ x ∈ Ico s t, HasDerivWithinAt W (W₁ x) (Ici x) x :=
    fun x hx => (hW x (by linarith only [hs, hx.1])).hasDerivWithinAt
  have hs0 : 0 ≤ s := by linarith only [hs]
  have ht0 : 0 ≤ t := hs0.trans hst
  have hbound : ∀ x ∈ Ico s t, ‖W₁ x‖ ≤ 6*‖W x‖+0 := by
    intro x hx
    have hx1 : 1 ≤ x := hs.trans hx.1
    simpa only [Real.norm_eq_abs, abs_of_pos (hWpos x (by linarith only [hx1])), add_zero]
      using hderivBound x hx1
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcont hright
    (show ‖W s‖ ≤ W s by rw [Real.norm_eq_abs, abs_of_pos (hWpos s hs0)]) hbound t ⟨hst, le_rfl⟩
  rw [gronwallBound_ε0, Real.norm_eq_abs, abs_of_pos (hWpos t ht0)] at hg
  have hexp : exp (6*(t-s)) ≤ exp 6 := exp_le_exp.mpr (by linarith only [hshort])
  have hgrowth : W t ≤ W s*exp 6 := hg.trans (mul_le_mul_of_nonneg_left hexp (hWpos s hs0).le)
  have htWeight := (quadratic_weight_sqrt (show 0 ≤ σ^2*t^2 by positivity)).1
  have hsWeight := (quadratic_weight_sqrt (show 0 ≤ σ^2*s^2 by positivity)).2
  have hleft := mul_le_mul_of_nonneg_right htWeight (hzpos t ht0).le
  have hright' := mul_le_mul_of_nonneg_right hsWeight (hzpos s hs0).le
  have hrightExp := mul_le_mul_of_nonneg_right hright' (exp_pos (6:ℝ)).le
  dsimp [W] at hgrowth
  dsimp [idealPrimarySize]
  nlinarith only [hleft, hgrowth, hrightExp]

theorem equation30_horizon_size_comparison {σ T H τ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ x, 0 ≤ x → HasDerivAt Z (Z₁ x) x)
    (hfluxZ : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*Z₁ u)
      (2*(1-σ^2*(σ^2*x^2))*Z x) x)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) (hT : 1 ≤ T) (hshort : H-T ≤ 1)
    (hτ : 0 ≤ τ) (hτH : τ ≤ H) :
    idealPrimarySize σ Z τ ≤ 2*exp 6*idealPrimarySize σ Z T := by
  by_cases hpre : τ ≤ T
  · have hbound := equation30_ideal_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hτ hpre
    have hpos : 0 ≤ idealPrimarySize σ Z T := mul_nonneg (sqrt_nonneg _)
      (equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 T (by linarith only [hT])).le
    have he : 1 ≤ exp (6:ℝ) := one_le_exp_iff.mpr (by norm_num)
    have hh := mul_le_mul_of_nonneg_right he hpos
    nlinarith only [hbound, hh]
  · exact equation30_short_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hT
      (le_of_not_ge hpre) (by linarith only [hshort, hτH])

theorem physical_horizon_size_bound {α : Type*} (center : α)
    (m v r w : α → ℝ → Space) {s₀ t₀ a ε T H Θ K e σ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hT : 1 ≤ T) (hTH : T ≤ H) (hHΘ : H ≤ Θ) (hshort : H-T ≤ 1)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e)
    (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hm : ∀ ξ τ, τ ∈ Icc 1 H → m ξ (physicalTime t₀ a ε τ) ≠ 0)
    (hv : ∀ ξ τ, τ ∈ Icc 1 H → v ξ (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ∀ ξ τ, τ ∈ Icc 1 H →
      ⟪m ξ (physicalTime t₀ a ε τ), v ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ∀ ξ τ, τ ∈ Icc 1 H →
      ⟪r ξ (physicalTime t₀ a ε τ), w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ 800*e*Θ^5)
    (hQ : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ 800*e*Θ^5)
    (hN : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5)
    (hVrel : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 1/Z τ-1| ≤ K*e*Θ^29)
    (hratio : ∀ ξ τ, τ ∈ Icc 1 H →
      |scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 0/scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 1+Z₁ τ/Z τ|
        ≤ 10*(K*e*Θ^29)) :
    ∀ ξ τ, τ ∈ Icc 1 H →
      ‖r ξ (physicalTime t₀ a ε τ)‖*‖w ξ (physicalTime t₀ a ε τ)‖ ≤
        64*exp 6*(‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖) := by
  have hcomparison (ξ : α) (τ : ℝ) (hτ : τ ∈ Icc 1 H) :=
    physical_ideal_size_comparison_order40 (m ξ) (v ξ) (r ξ) (w ξ) hs₀ hε hσ hσsmall
      (hm ξ τ hτ) (hv ξ τ hτ) (hmv ξ τ hτ) (hrw ξ τ hτ)
      hΘ hK he hεe hsmall hτ.1 (hτ.2.trans hHΘ) hZ hfluxZ hZ0 hZ₁0
      (hP ξ τ hτ) (hQ ξ τ hτ) (hN ξ τ hτ) (hVrel ξ τ hτ) (hratio ξ τ hτ)
  have htarget := (hcomparison center T ⟨hT, hTH⟩).1
  intro ξ τ hτ
  have hcurrent := (hcomparison ξ τ hτ).2
  have hideal := equation30_horizon_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hT hshort
    (by linarith only [hτ.1] : 0 ≤ τ) hτ.2
  have hh := mul_le_mul_of_nonneg_left hideal hs₀.le
  have ht := mul_le_mul_of_nonneg_left htarget (exp_pos (6:ℝ)).le
  nlinarith only [ht, hcurrent, hh]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalNormBounds.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Actual Euclidean norm estimates for the scaled moving coordinates. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace

theorem frame_coordinate_abs_le_norm (p q x : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) (i : Fin 3) :
    |frameCoordinates p q x i| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (frame p q i) x
  simpa only [frameCoordinates, (frame_orthonormal p q hp hq hpq).norm_eq_one i, one_mul] using h

theorem norm_le_frame_norm3 (p q x : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    ‖x‖ ≤ norm3 (frameCoordinates p q x 0) (frameCoordinates p q x 1) (frameCoordinates p q x 2) := by
  have heq := (frameBasis p q hp hq hpq).sum_repr' x
  calc
    ‖x‖ = ‖∑ i : Fin 3, ⟪frameBasis p q hp hq hpq i,x⟫_ℝ • frameBasis p q hp hq hpq i‖ :=
      congrArg norm heq.symm
    _ ≤ ∑ i : Fin 3, ‖⟪frameBasis p q hp hq hpq i,x⟫_ℝ • frameBasis p q hp hq hpq i‖ :=
      norm_sum_le _ _
    _ = _ := by
      simp only [norm_smul, Real.norm_eq_abs, frameBasis_apply,
        (frame_orthonormal p q hp hq hpq).norm_eq_one, mul_one, Fin.sum_univ_three, norm3, frameCoordinates]

theorem scaledRay_norm_le_norm3 (m v r : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖r (physicalTime t₀ a ε τ)‖ ≤ s₀*norm3
      (scaledRay m v r s₀ t₀ a ε τ 0) (scaledRay m v r s₀ t₀ a ε τ 1)
      (scaledRay m v r s₀ t₀ a ε τ 2) := by
  have hh := norm_le_frame_norm3 (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (r (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)
  change ‖r (physicalTime t₀ a ε τ)‖ ≤ norm3
    (movingRay m v r (physicalTime t₀ a ε τ) 0) (movingRay m v r (physicalTime t₀ a ε τ) 1)
    (movingRay m v r (physicalTime t₀ a ε τ) 2) at hh
  simp_rw [← scaledRay_restore m v r (ne_of_gt hs₀) (ne_of_gt hε)] at hh
  norm_num [rayScale, Fin.ext_iff, norm3, abs_mul, abs_of_pos hs₀, abs_of_pos hε] at hh
  dsimp [norm3]
  have hbound := mul_le_mul_of_nonneg_left hε1
    (show 0 ≤ s₀*|scaledRay m v r s₀ t₀ a ε τ 1| by positivity)
  nlinarith only [hh, hbound]

theorem scaledVelocity_norm_le_norm3 (m v w : ℝ → Space) {t₀ a ε τ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖w (physicalTime t₀ a ε τ)‖ ≤ norm3
      (scaledVelocity m v w t₀ a ε τ 0) (scaledVelocity m v w t₀ a ε τ 1)
      (scaledVelocity m v w t₀ a ε τ 2) := by
  have hh := norm_le_frame_norm3 (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (w (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)
  change ‖w (physicalTime t₀ a ε τ)‖ ≤ norm3
    (movingVelocity m v w (physicalTime t₀ a ε τ) 0) (movingVelocity m v w (physicalTime t₀ a ε τ) 1)
    (movingVelocity m v w (physicalTime t₀ a ε τ) 2) at hh
  simp_rw [← scaledVelocity_restore m v w (ne_of_gt hε)] at hh
  norm_num [velocityScale, Fin.ext_iff, norm3, abs_mul, abs_of_pos hε] at hh
  dsimp [norm3]
  have h0 := mul_le_mul_of_nonneg_right hε1 (abs_nonneg (scaledVelocity m v w t₀ a ε τ 0))
  have h2 := mul_le_mul_of_nonneg_right hε1 (abs_nonneg (scaledVelocity m v w t₀ a ε τ 2))
  nlinarith only [hh, h0, h2]

theorem physical_size_ge_second (m v r w : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : 0 < s₀) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hN : 1/2 ≤ scaledRay m v r s₀ t₀ a ε τ 2)
    (hV : 0 ≤ scaledVelocity m v w t₀ a ε τ 1) :
    s₀*scaledVelocity m v w t₀ a ε τ 1/2 ≤
      ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ := by
  have hn := frame_coordinate_abs_le_norm (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (r (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) 2
  change |movingRay m v r (physicalTime t₀ a ε τ) 2| ≤ _ at hn
  rw [← scaledRay_restore m v r (ne_of_gt hs₀) hε 2] at hn
  norm_num [rayScale, Fin.ext_iff] at hn
  have hnpos : 0 ≤ scaledRay m v r s₀ t₀ a ε τ 2 := by linarith only [hN]
  rw [abs_of_pos hs₀, abs_of_nonneg hnpos] at hn
  have hr : s₀/2 ≤ ‖r (physicalTime t₀ a ε τ)‖ := by
    nlinarith only [hn, mul_le_mul_of_nonneg_left hN hs₀.le]
  have hw := frame_coordinate_abs_le_norm (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (w (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) 1
  change |movingVelocity m v w (physicalTime t₀ a ε τ) 1| ≤ _ at hw
  rw [← scaledVelocity_restore m v w hε 1] at hw
  norm_num [velocityScale, Fin.ext_iff] at hw
  rw [abs_of_nonneg hV] at hw
  have hp := mul_le_mul hr hw hV (norm_nonneg _)
  nlinarith only [hp]

theorem physical_size_le_scaled_state (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ Θ ρ P₀ Q₀ : ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hΘ : 1 ≤ Θ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2)
    (hP₀ : |P₀| ≤ Θ^2) (hQ₀ : |Q₀| ≤ 2*Θ^2)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0-P₀| ≤ ρ)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1-Q₀| ≤ ρ)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2-1| ≤ ρ) :
    ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ ≤
      49*s₀*Θ^4*(|scaledVelocity m v w t₀ a ε τ 0|+|scaledVelocity m v w t₀ a ε τ 1|) := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  have hpair := scaled_pairing_zero m v r w (ne_of_gt hs₀) (ne_of_gt hε) hm hv hmv hrw
  obtain ⟨hn, hp, hq, hnabs, hw, _, _⟩ := ray_geometric_bounds (ε := ε) (U := V 0) (V := V 1)
    hΘ hρ0 hρ hP₀ hQ₀ hP hQ hN
  have hNne : R 2 ≠ 0 := by linarith only [hn]
  have hthird := thirdVelocity_of_pairing R V hNne hpair
  rw [← hthird] at hw
  have hΘ2 : 1 ≤ Θ^2 := one_le_pow₀ hΘ
  have hR : norm3 (R 0) (R 1) (R 2) ≤ 7*Θ^2 := by
    dsimp [norm3]
    linarith only [hp, hq, hnabs, hΘ2]
  have hV : norm3 (V 0) (V 1) (V 2) ≤ 7*Θ^2*(|V 0|+|V 1|) := by
    dsimp [norm3]
    have ht := mul_le_mul_of_nonneg_right hΘ2 (add_nonneg (abs_nonneg (V 0)) (abs_nonneg (V 1)))
    nlinarith only [hw, ht]
  have hrn := scaledRay_norm_le_norm3 m v r hs₀ hε hε1 hm hv hmv
  have hwn := scaledVelocity_norm_le_norm3 m v w hε hε1 hm hv hmv
  have hr' : ‖r (physicalTime t₀ a ε τ)‖ ≤ 7*s₀*Θ^2 := by
    nlinarith only [hrn, mul_le_mul_of_nonneg_left hR hs₀.le]
  have hw' := hwn.trans hV
  have hb := mul_le_mul hr' hw' (norm_nonneg _) (show 0 ≤ 7*s₀*Θ^2 by positivity)
  nlinarith only [hb]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketTargetAmplification.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Actual target amplification and the resulting exponential gain for
bounded history sizes and the packet amplitude chosen at target.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketGrowth InnerProductSpace

theorem equation30_target_exp_le {σ T Θ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hTtarget : 1/σ ≤ T) (hTΘ : T ≤ Θ)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    exp (1/(4*σ)) ≤ Θ*Z T := by
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hx : 1 ≤ σ*T := by
    have hh := (div_le_iff₀ hσ).mp hTtarget
    nlinarith only [hh]
  have hxpos : 0 < σ*T := by positivity
  have hgrowth := equation30_endpoint_exponential (sq_pos_of_pos hσ)
    (by nlinarith only [hσ, hσsmall] : σ^2 ≤ 1/16)
    (fun t ht => hZ t ht.1) (fun t ht => hfluxZ t ht.1) hZ0 hZ₁0
  rw [sqrt_sq hσ.le] at hgrowth
  have hpost := equation30_post_inversion_lower hσ hσsmall hZ hfluxZ hZ0 hZ₁0 (σ*T) hx
  rw [mul_div_cancel_left₀ T (ne_of_gt hσ)] at hpost
  have hraw : exp (1/(4*σ)) ≤ (σ*T)*Z T := by
    have hh := (div_le_iff₀ hxpos).mp hpost.1
    nlinarith only [hgrowth, hh]
  have hcoeff : σ*T ≤ Θ := by
    have hh := mul_le_mul_of_nonneg_right (show σ ≤ 1 by linarith only [hσsmall]) hTpos.le
    nlinarith only [hh, hTΘ]
  exact hraw.trans (mul_le_mul_of_nonneg_right hcoeff hpost.2.le)

theorem physical_target_exponential_lower (m v r w : ℝ → Space)
    {s₀ t₀ a ε σ T Θ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : ε ≠ 0) (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hTtarget : 1/σ ≤ T) (hTΘ : T ≤ Θ)
    (hm : m (physicalTime t₀ a ε T) ≠ 0) (hv : v (physicalTime t₀ a ε T) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε T),v (physicalTime t₀ a ε T)⟫_ℝ = 0)
    (hN : 1/2 ≤ scaledRay m v r s₀ t₀ a ε T 2)
    (hV : |scaledVelocity m v w t₀ a ε T 1/Z T-1| ≤ 1/2)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    0 < ‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖ ∧
      s₀*exp (1/(4*σ)) ≤ 4*Θ*(‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖) := by
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hΘpos : 0 < Θ := hTpos.trans_le hTΘ
  have hZpos := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 T hTpos.le
  have hVlower : Z T/2 ≤ scaledVelocity m v w t₀ a ε T 1 := by
    have hh := (abs_le.mp hV).1
    have hr : 1/2 ≤ scaledVelocity m v w t₀ a ε T 1/Z T := by linarith only [hh]
    have hb := (le_div_iff₀ hZpos).mp hr
    nlinarith only [hb]
  have hVpos : 0 < scaledVelocity m v w t₀ a ε T 1 := by linarith only [hVlower, hZpos]
  have hsize := physical_size_ge_second m v r w hs₀ hε hm hv hmv hN hVpos.le
  have hsizepos : 0 < ‖r (physicalTime t₀ a ε T)‖*‖w (physicalTime t₀ a ε T)‖ :=
    lt_of_lt_of_le (by positivity) hsize
  have hexp := equation30_target_exp_le hσ hσsmall hTtarget hTΘ hZ hfluxZ hZ0 hZ₁0
  have h1 := mul_le_mul_of_nonneg_left hexp hs₀.le
  have h2 := mul_le_mul_of_nonneg_left hVlower (show 0 ≤ 2*s₀*Θ by positivity)
  have h3 := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 4*Θ by positivity)
  exact ⟨hsizepos, by nlinarith only [h1, h2, h3]⟩

/-- A bounded physical history size, or the numerator used to choose a
packet amplitude, gains the actual target's exponential factor. -/
theorem ratio_bound_from_target_growth {s₀ Θ x target value bound : ℝ}
    (hs₀ : 0 < s₀) (hΘ : 0 < Θ) (hbound : 0 ≤ bound) (hvalue : value ≤ bound)
    (hgrowth : s₀*exp x ≤ 4*Θ*target) :
    0 < target ∧ value/target ≤ (4*Θ*bound/s₀)*exp (-x) := by
  have hleft : 0 < s₀*exp x := mul_pos hs₀ (exp_pos x)
  have htarget : 0 < target := by
    by_contra hn
    have hnon : target ≤ 0 := le_of_not_gt hn
    have hmul : 4*Θ*target ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hnon
    linarith only [hleft, hgrowth, hmul]
  have hexp : exp x*exp (-x) = 1 := by rw [← exp_add]; simp
  have hscaled : s₀ ≤ 4*Θ*target*exp (-x) := by
    have hh := mul_le_mul_of_nonneg_right hgrowth (exp_pos (-x)).le
    simpa only [mul_assoc, hexp, mul_one] using hh
  have hb : bound ≤ ((4*Θ*bound/s₀)*exp (-x))*target := by
    calc
      bound = (bound/s₀)*s₀ := by field_simp
      _ ≤ (bound/s₀)*(4*Θ*target*exp (-x)) :=
        mul_le_mul_of_nonneg_left hscaled (div_nonneg hbound hs₀.le)
      _ = _ := by ring
  exact ⟨htarget, (div_le_iff₀ htarget).mpr (hvalue.trans hb)⟩

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketAmplitudeBounds.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Bounds for the actual source choice of the packet amplitude. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketGrowth

def primaryAmplitude (δ hchild : ℝ) (r w : ℝ → Space) (t : ℝ) : ℝ :=
  δ*hchild/(‖r t‖*‖w t‖)

theorem primaryAmplitude_nonneg (δ hchild : ℝ) (r w : ℝ → Space) (t : ℝ)
    (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) : 0 ≤ primaryAmplitude δ hchild r w t := by
  unfold primaryAmplitude
  positivity

theorem primaryAmplitude_target_identity (δ hchild : ℝ) (r w : ℝ → Space) (t : ℝ)
    (ht : 0 < ‖r t‖*‖w t‖) :
    primaryAmplitude δ hchild r w t*(‖r t‖*‖w t‖) = δ*hchild := by
  unfold primaryAmplitude
  exact div_mul_cancel₀ _ (ne_of_gt ht)

theorem primaryAmplitude_exponential_bound (r w : ℝ → Space)
    {δ hchild s₀ Θ x t : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) (hs₀ : 0 < s₀) (hΘ : 0 < Θ)
    (hgrowth : s₀*exp x ≤ 4*Θ*(‖r t‖*‖w t‖)) :
    primaryAmplitude δ hchild r w t ≤ (4*Θ*δ*hchild/s₀)*exp (-x) := by
  have hb := (ratio_bound_from_target_growth hs₀ hΘ (mul_nonneg hδ hh) le_rfl hgrowth).2
  simpa only [primaryAmplitude, mul_assoc] using hb

/-- The profile-weighted amplitude is bounded uniformly on the full
forward horizon, including before scaled time one. -/
theorem primaryAmplitude_profile_bound (r w : ℝ → Space)
    {δ hchild s₀ σ T H targetTime : ℝ} {Z Z₁ : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) (hs₀ : 0 < s₀)
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT : 1 ≤ T) (hshort : H-T ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hlower : s₀*idealPrimarySize σ Z T/4 ≤ ‖r targetTime‖*‖w targetTime‖) :
    ∀ τ ∈ Icc 0 H, primaryAmplitude δ hchild r w targetTime*Z τ ≤ 8*exp 6*δ*hchild/s₀ := by
  let A := primaryAmplitude δ hchild r w targetTime
  have hA : 0 ≤ A := primaryAmplitude_nonneg δ hchild r w targetTime hδ hh
  have hZpos := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hIpos : 0 < idealPrimarySize σ Z T :=
    mul_pos (sqrt_pos.mpr (by positivity)) (hZpos T hT0)
  have htarget : 0 < ‖r targetTime‖*‖w targetTime‖ :=
    lt_of_lt_of_le (div_pos (mul_pos hs₀ hIpos) (by norm_num)) hlower
  have hid : A*(‖r targetTime‖*‖w targetTime‖) = δ*hchild :=
    primaryAmplitude_target_identity δ hchild r w targetTime htarget
  have hl : s₀*A*idealPrimarySize σ Z T ≤ 4*δ*hchild := by
    have hb := mul_le_mul_of_nonneg_left hlower hA
    rw [hid] at hb
    nlinarith only [hb]
  intro τ hτ
  have hroot : 1 ≤ sqrt (1+(σ^2*τ^2)^2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg (σ^2*τ^2)])
  have hz : Z τ ≤ idealPrimarySize σ Z τ := by
    have hb := mul_le_mul_of_nonneg_right hroot (hZpos τ hτ.1).le
    simpa only [one_mul, idealPrimarySize] using hb
  have hi := equation30_horizon_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hT hshort hτ.1 hτ.2
  have hz' := hz.trans hi
  have h1 := mul_le_mul_of_nonneg_left hz' (mul_nonneg hs₀.le hA)
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*exp (6:ℝ) by positivity)
  apply (le_div_iff₀ hs₀).mpr
  change A*Z τ*s₀ ≤ 8*exp 6*δ*hchild
  nlinarith only [h1, h2]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketGeometryData.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Literal physical data and scale guards for one geometric propagation stage.
The record contains no amplification, sign, size, or frame-renewal conclusion.
-/

noncomputable section

namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  InnerProductSpace ContinuousLinearMap

structure PhysicalGeometryData (α : Type*) where
  center : α
  B : ℝ → Space →L[ℝ] Space
  B₁ : ℝ → Space →L[ℝ] Space
  M : α → ℝ → Space →L[ℝ] Space
  E : α → ℝ → Space →L[ℝ] Space
  m : ℝ → Space
  v : ℝ → Space
  r : α → ℝ → Space
  w : α → ℝ → Space
  c : ℝ
  s₀ : ℝ
  t₀ : ℝ
  a : ℝ
  ε : ℝ
  σ : ℝ
  y : ℝ
  Θ : ℝ
  H : ℝ
  G : ℝ
  d : ℝ
  lam : ℝ
  δ : ℝ
  hchild : ℝ
  S : Set ℝ
  sigma_pos : 0 < σ
  sigma_small : σ ≤ 1/4
  y_pos : 0 < y
  y_small : y ≤ 1/2
  target_le_horizon : y⁻¹/σ ≤ H
  horizon_le_Theta : H ≤ Θ
  short_extension : H-y⁻¹/σ ≤ 1
  a_lower : 1/2 ≤ a
  epsilon_pos : 0 < ε
  Theta_lower : 1 ≤ Θ
  G_lower : 1 ≤ G
  d_nonneg : 0 ≤ d
  ray_scale_pos : 0 < s₀
  slope_nonneg : 0 ≤ lam
  delta_nonneg : 0 ≤ δ
  child_nonneg : 0 ≤ hchild
  small : 1000000*neighborStabilityConstant*(16*(ε*Θ*(4*G)^2+d))*Θ^40 ≤ 1
  compression_guard : 60*(G+d)*(y⁻¹/σ)*ε < a
  time_maps : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S
  M_continuous : ∀ ξ, ContinuousOn (M ξ) S
  B_derivative : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t
  old_ray_equation : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t
  old_velocity_equation : ∀ t ∈ S, HasDerivWithinAt v
    (-(B t) (v t)+(2*⟪m t,(B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t
  ray_equation : ∀ ξ t, t ∈ S → HasDerivWithinAt (r ξ) (-(M ξ t).adjoint (r ξ t)) S t
  velocity_equation : ∀ ξ t, t ∈ S → HasDerivWithinAt (w ξ)
    (-(M ξ t) (w ξ t)+(2*⟪r ξ t,(M ξ t) (w ξ t)⟫_ℝ/‖r ξ t‖^2) • r ξ t) S t
  old_ray_nonzero : ∀ t ∈ S, m t ≠ 0
  old_velocity_nonzero : ∀ t ∈ S, v t ≠ 0
  old_tangent : ∀ t ∈ S, ⟪m t,v t⟫_ℝ = 0
  initial_tangent : ∀ ξ, ⟪r ξ t₀,w ξ t₀⟫_ℝ = 0
  B_bound : ∀ t ∈ S, ‖B t‖ ≤ G
  B_derivative_bound : ∀ t ∈ S, ‖B₁ t‖ ≤ G^2
  E_bound : ∀ ξ t, t ∈ S → ‖E ξ t‖ ≤ d
  parent_decomposition : ∀ ξ t, t ∈ S → M ξ t = B t+
    primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t))+E ξ t
  initial_coupling : rescaledFrame B m v t₀ a ε 0 0 1 = a
  initial_tilt : rescaledFrame B m v t₀ a ε 0 2 1 = a*σ^2
  initial_shear : rescaledShear c m v t₀ a ε 0 = a/ε^2
  initial_ray_error : ∀ ξ,
    norm3 (scaledRay m v (r ξ) s₀ t₀ a ε 0 0) (scaledRay m v (r ξ) s₀ t₀ a ε 0 1)
      (scaledRay m v (r ξ) s₀ t₀ a ε 0 2-1) ≤ 16*(ε*Θ*(4*G)^2+d)
  initial_velocity_error : ∀ ξ, |scaledVelocity m v (w ξ) t₀ a ε 0 1-1|+
    |scaledVelocity m v (w ξ) t₀ a ε 0 0+lam| ≤ 16*(ε*Θ*(4*G)^2+d)

namespace PhysicalGeometryData

variable {α : Type*}

def error (D : PhysicalGeometryData α) : ℝ := 16*(D.ε*D.Θ*(4*D.G)^2+D.d)

def target (D : PhysicalGeometryData α) : ℝ := D.y⁻¹/D.σ

def time (D : PhysicalGeometryData α) (τ : ℝ) : ℝ := physicalTime D.t₀ D.a D.ε τ

def targetTime (D : PhysicalGeometryData α) : ℝ := D.time D.target

def ray (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ) : Fin 3 → ℝ :=
  scaledRay D.m D.v (D.r ξ) D.s₀ D.t₀ D.a D.ε τ

def velocity (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ) : Fin 3 → ℝ :=
  scaledVelocity D.m D.v (D.w ξ) D.t₀ D.a D.ε τ

def size (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ) : ℝ :=
  ‖D.r ξ (D.time τ)‖*‖D.w ξ (D.time τ)‖

def targetSize (D : PhysicalGeometryData α) : ℝ := D.size D.center D.target

def amplitude (D : PhysicalGeometryData α) : ℝ :=
  primaryAmplitude D.δ D.hchild (D.r D.center) (D.w D.center) D.targetTime

def nextCoupling (D : PhysicalGeometryData α) : ℝ :=
  normalizedCoupling (D.M D.center D.targetTime)
    (D.r D.center D.targetTime) (D.w D.center D.targetTime)

def nextTilt (D : PhysicalGeometryData α) : ℝ :=
  normalizedTilt (D.M D.center D.targetTime)
    (D.r D.center D.targetTime) (D.w D.center D.targetTime)

def nextCompression (D : PhysicalGeometryData α) : ℝ :=
  normalizedCoupling (D.M D.center D.targetTime)
    (D.r D.center D.targetTime) (D.r D.center D.targetTime)

def targetShear (D : PhysicalGeometryData α) : ℝ :=
  primaryShear D.c D.m D.v D.targetTime

end PhysicalGeometryData

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketShearMotion.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Actual shear motion, exposed for the compression scale guard. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketCoefficientControl InnerProductSpace ContinuousLinearMap

theorem physical_shear_motion_bound
    {B B₁ E : ℝ → Space →L[ℝ] Space} {m v : ℝ → Space}
    {c t₀ a ε Θ G d β : ℝ} {S : Set ℝ}
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hsmall : 16*(ε*Θ*(4*G)^2+d) ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t)+
      (2*⟪m t,(B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t,v t⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G^2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a*β)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a/ε^2) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    ε ≤ e ∧ ∀ τ ∈ Icc 0 Θ, |ε^2*rescaledShear c m v t₀ a ε τ/a-1| ≤ e := by
  let e := 16*(ε*Θ*(4*G)^2+d)
  let Bf := rescaledFrame B m v t₀ a ε
  let Ef := rescaledFrame E m v t₀ a ε
  let Hf := rescaledShear c m v t₀ a ε
  let Df : ℝ → Fin 3 → Fin 3 → ℝ := fun τ i j =>
    frameMatrixRate (B (physicalTime t₀ a ε τ)) (B₁ (physicalTime t₀ a ε τ))
      (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))) i j*(ε/a)
  let H₁f : ℝ → ℝ := fun τ => -(Bf τ 0 0+Bf τ 1 1)*Hf τ*(ε/a)
  have ha0 : 0 < a := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hscale : |ε/a| ≤ 2*ε := by
    rw [abs_div, abs_of_pos hε, abs_of_pos ha0, div_le_iff₀ ha0]
    nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr ha)]
  have hBF : ∀ τ ∈ Icc 0 Θ, ∀ i j, |Bf τ i j| ≤ 4*G := by
    intro τ hτ i j
    have ht := hmap hτ
    exact (frameMatrix_abs_le _ _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht)) i j).trans
      ((hB _ ht).trans (by linarith))
  have hEF : ∀ τ ∈ Icc 0 Θ, ∀ i j, |Ef τ i j| ≤ d := by
    intro τ hτ i j
    have ht := hmap hτ
    exact (frameMatrix_abs_le _ _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht)) i j).trans (hE _ ht)
  have hDF : ∀ τ ∈ Icc 0 Θ, ∀ i j,
      HasDerivWithinAt (fun s => Bf s i j) (Df τ i j) (Icc 0 Θ) τ := by
    intro τ hτ i j
    have ht := hmap hτ
    exact (frameMatrix_hasDerivWithinAt (hBd _ ht) (hmd _ ht) (hvd _ ht)
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht) i j).comp τ
        (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap
  have hDFbound : ∀ τ ∈ Icc 0 Θ, ∀ i j, |Df τ i j| ≤ 2*ε*(4*G)^2 := by
    intro τ hτ i j
    have ht := hmap hτ
    have hrate := frameMatrixRate_abs_le (B (physicalTime t₀ a ε τ))
      (B₁ (physicalTime t₀ a ε τ)) _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht)) i j
    have hnormsq : ‖B (physicalTime t₀ a ε τ)‖^2 ≤ G^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hB _ ht) 2
    have hrate' : |frameMatrixRate (B (physicalTime t₀ a ε τ)) (B₁ (physicalTime t₀ a ε τ))
        (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))) i j| ≤ 13*G^2 := by
      linarith only [hrate, hnormsq, hB₁ _ ht]
    dsimp [Df]
    rw [abs_mul]
    calc
      _ ≤ (13*G^2)*(2*ε) := mul_le_mul hrate' hscale (abs_nonneg _) (by positivity)
      _ ≤ 2*ε*(4*G)^2 := by nlinarith only [mul_nonneg hε.le (sq_nonneg G)]
  have hHF : ∀ τ ∈ Icc 0 Θ, HasDerivWithinAt Hf (H₁f τ) (Icc 0 Θ) τ := by
    intro τ hτ
    have ht := hmap hτ
    exact (primaryShear_hasDerivWithinAt (B (physicalTime t₀ a ε τ)) c (hmd _ ht)
      (hvd _ ht) (hm0 _ ht) (hv0 _ ht) (hmv _ ht)).comp τ
        (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap
  have hHFbound : ∀ τ ∈ Icc 0 Θ, |H₁f τ| ≤ (4*ε*(4*G))*|Hf τ| := by
    intro τ hτ
    have ht := hmap hτ
    have hrate := primaryShear_rate_bound (B (physicalTime t₀ a ε τ)) c m v _
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht)
    have hrate' : |-(Bf τ 0 0+Bf τ 1 1)*Hf τ| ≤ 2*G*|Hf τ| := by
      exact hrate.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hB _ ht) (by norm_num)) (abs_nonneg _))
    dsimp [H₁f]
    rw [abs_mul]
    calc
      _ ≤ (2*G*|Hf τ|)*(2*ε) := mul_le_mul hrate' hscale (abs_nonneg _) (by positivity)
      _ ≤ (4*ε*(4*G))*|Hf τ| := by
        nlinarith only [mul_nonneg (mul_nonneg hε.le hG0) (abs_nonneg (Hf τ))]
  have herr := normalized_motion_errors_within ha hε hΘ (show 1 ≤ 4*G by linarith)
    hd hsmall hBF hEF (fun τ hτ => hDF τ hτ 0 1) (fun τ hτ => hDF τ hτ 2 1)
    (fun τ hτ => hDFbound τ hτ 0 1) (fun τ hτ => hDFbound τ hτ 2 1)
    hHF hHFbound hb0 hk0 hh0
  exact ⟨herr.1, fun τ hτ => (herr.2 τ hτ).2.2.1⟩

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketGeometryGuards.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Consequences of the literal numerical guards for a physical geometry stage. -/

noncomputable section


namespace EulerPacketMovingFrame.PhysicalGeometryData

open Set Real EulerSmoothLimit EulerPacketRay EulerPacketFrameQuantitative

variable {α : Type*} (D : PhysicalGeometryData α)

theorem a_pos : 0 < D.a := by linarith only [D.a_lower]
theorem Theta_pos : 0 < D.Θ := by linarith only [D.Theta_lower]
theorem error_nonneg : 0 ≤ D.error := by unfold error; positivity [D.epsilon_pos, D.Theta_pos, D.d_nonneg]

theorem target_from_sigma : 1/D.σ ≤ D.target := by
  have hy : 1 ≤ D.y⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ D.y_pos).mpr
    linarith only [D.y_small]
  exact div_le_div_of_nonneg_right hy D.sigma_pos.le

theorem target_one : 1 ≤ D.target := by
  have hs : 1 ≤ 1/D.σ := (le_div_iff₀ D.sigma_pos).mpr (by linarith only [D.sigma_small])
  exact hs.trans D.target_from_sigma

theorem target_pos : 0 < D.target := lt_of_lt_of_le zero_lt_one D.target_one
theorem horizon_one : 1 ≤ D.H := D.target_one.trans D.target_le_horizon
theorem horizon_pos : 0 < D.H := lt_of_lt_of_le zero_lt_one D.horizon_one
theorem target_le_Theta : D.target ≤ D.Θ := D.target_le_horizon.trans D.horizon_le_Theta

theorem sigma_Theta : 1 ≤ D.σ*D.Θ := by
  have h := (div_le_iff₀ D.sigma_pos).mp (D.target_from_sigma.trans D.target_le_Theta)
  nlinarith only [h]

theorem target_scale : 1 ≤ D.σ^2*D.target^2 := by
  have h : 1 ≤ D.σ*D.target := by
    have hh := (div_le_iff₀ D.sigma_pos).mp D.target_from_sigma
    nlinarith only [hh]
  have hh := mul_le_mul h h (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ D.σ*D.target)
  nlinarith only [hh]

theorem time_mem {τ : ℝ} (hτ : τ ∈ Icc 0 D.H) : D.time τ ∈ D.S :=
  D.time_maps ⟨hτ.1, hτ.2.trans D.horizon_le_Theta⟩

theorem target_time_mem : D.targetTime ∈ D.S :=
  D.time_mem ⟨D.target_pos.le, D.target_le_horizon⟩

theorem error_le_half : D.error ≤ 1/2 := by
  have hp := scaled_power_le D.Theta_lower
    ((by norm_num : (1:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge) D.error_nonneg
    (by decide : 0 ≤ 40)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  norm_num only [pow_zero, mul_one] at hp
  nlinarith only [hp, hs]

theorem error_le_one : D.error ≤ 1 := D.error_le_half.trans (by norm_num)

theorem epsilon_le_error : D.ε ≤ D.error := by
  have hg : 1 ≤ (4*D.G)^2 := by nlinarith only [D.G_lower, sq_nonneg (D.G-1)]
  have hc : 1 ≤ D.Θ*(4*D.G)^2 := by
    simpa only [one_mul] using mul_le_mul D.Theta_lower hg
      (by norm_num : (0:ℝ) ≤ 1) D.Theta_pos.le
  have hh := mul_le_mul_of_nonneg_left hc D.epsilon_pos.le
  unfold error
  nlinarith only [hh, D.d_nonneg, D.epsilon_pos]

theorem epsilon_le_one : D.ε ≤ 1 := D.epsilon_le_error.trans D.error_le_one

theorem ray_error_small : 800*D.error*D.Θ^5 ≤ 1/2 := by
  have hp := scaled_power_le D.Theta_lower
    ((by norm_num : (1:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge) D.error_nonneg
    (by decide : 5 ≤ 40)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  nlinarith only [hp, hs]

theorem relative_error_small : neighborStabilityConstant*D.error*D.Θ^29 ≤ 1/2 := by
  have hK : 0 ≤ neighborStabilityConstant := (by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.Theta_lower (by decide : 29 ≤ 40))
    (mul_nonneg hK D.error_nonneg)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  nlinarith only [hp, hs]

theorem scalar_error_small : 4*exp 6*(400000000*D.error*D.Θ^29) ≤ 1 := by
  have hr := D.relative_error_small
  have hK : 0 ≤ neighborStabilityConstant :=
    (by norm_num : (0:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.Theta_lower (by decide : 29 ≤ 40))
    (mul_nonneg hK D.error_nonneg)
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  unfold neighborStabilityConstant at hp hs hr
  nlinarith only [hp, hs, hr]

theorem propagator_small : 8000000*D.error*D.Θ^21 ≤ 1 := by
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ D.Theta_lower (by decide : 21 ≤ 40)) D.error_nonneg
  have hk : 0 ≤ neighborStabilityConstant-8 := by linarith only [neighborStabilityConstant_ge]
  have hmul := mul_nonneg hk (mul_nonneg D.error_nonneg (pow_nonneg D.Theta_pos.le 40))
  have hs := D.small
  change 1000000*neighborStabilityConstant*D.error*D.Θ^40 ≤ 1 at hs
  nlinarith only [hp, hmul, hs]

theorem action_error (ξ : α) {τ : ℝ} (hτ : τ ∈ Icc 0 D.H) :
    ∀ i j, |scaledAction (D.M ξ (D.time τ)) D.m D.v D.a D.ε (D.time τ) i j-
      idealVelocityEntry (D.σ^2) i j| ≤ 3*D.error := by
  have h := physical_matrix_errors D.a_lower D.epsilon_pos D.Theta_lower D.G_lower D.d_nonneg
    D.error_le_one D.time_maps D.B_derivative D.old_ray_equation D.old_velocity_equation
    D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.B_bound D.B_derivative_bound
    (D.E_bound ξ) (D.parent_decomposition ξ) D.initial_coupling D.initial_tilt D.initial_shear
  exact (h.2 τ ⟨hτ.1, hτ.2.trans D.horizon_le_Theta⟩).2.1

theorem target_shear_lower : D.a/(2*D.ε^2) ≤ D.targetShear := by
  have hh := physical_shear_motion_bound D.a_lower D.epsilon_pos D.Theta_lower D.G_lower D.d_nonneg
    D.error_le_one D.time_maps D.B_derivative D.old_ray_equation D.old_velocity_equation
    D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.B_bound D.B_derivative_bound
    (D.E_bound D.center) D.initial_coupling D.initial_tilt D.initial_shear
  have hb := (abs_le.mp (hh.2 D.target ⟨D.target_pos.le, D.target_le_Theta⟩)).1
  have hratio : 1/2 ≤ D.ε^2*D.targetShear/D.a := by
    change -D.error ≤ D.ε^2*D.targetShear/D.a-1 at hb
    linarith only [hb, D.error_le_half]
  have hmul := (le_div_iff₀ D.a_pos).mp hratio
  apply (div_le_iff₀ (show 0 < 2*D.ε^2 by positivity [D.epsilon_pos])).mpr
  nlinarith only [hmul]

theorem target_shear_pos : 0 < D.targetShear :=
  lt_of_lt_of_le (by positivity [D.a_pos, D.epsilon_pos]) D.target_shear_lower

theorem compression_domination :
    30*(‖D.B D.targetTime‖+‖D.E D.center D.targetTime‖)*D.target < D.targetShear*D.ε := by
  have hguard := D.compression_guard
  change 60*(D.G+D.d)*D.target*D.ε < D.a at hguard
  have hlower := mul_le_mul_of_nonneg_right D.target_shear_lower D.epsilon_pos.le
  have heq : (D.a/(2*D.ε^2))*D.ε = D.a/(2*D.ε) := by
    field_simp [ne_of_gt D.epsilon_pos]
  rw [heq] at hlower
  have hsmall : 30*(D.G+D.d)*D.target < D.a/(2*D.ε) :=
    (lt_div_iff₀ (show 0 < 2*D.ε by positivity [D.epsilon_pos])).mpr (by nlinarith only [hguard])
  have hnorm := add_le_add (D.B_bound _ D.target_time_mem) (D.E_bound D.center _ D.target_time_mem)
  have hm := mul_le_mul_of_nonneg_right hnorm (show 0 ≤ 30*D.target by positivity [D.target_pos])
  have hfirst : 30*(‖D.B D.targetTime‖+‖D.E D.center D.targetTime‖)*D.target ≤
      30*(D.G+D.d)*D.target := by nlinarith only [hm]
  exact hfirst.trans_lt (hsmall.trans_le hlower)

end EulerPacketMovingFrame.PhysicalGeometryData

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalSign.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The pressure numerator of the actual primary is positive.  The scale
condition `1 ≤ σ * Θ` is the source horizon condition; the smallness of the
matrix and ray errors is converted to smallness relative to `σ^2`.
-/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketRay EulerPacketGrowth EulerPacketFrameStability
  EulerPacketFrameQuantitative InnerProductSpace

theorem controlled_pressure_ratio_lower
    {A : Fin 3 → Fin 3 → ℝ} {σ Θ K e τ P Q N r : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e)
    (hσΘ : 1 ≤ σ*Θ) (hτ : 1 ≤ τ) (hτΘ : τ ≤ Θ) (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : |P-σ^2*τ^2| ≤ 800*e*Θ^5)
    (hQ : |Q-(-2*σ^2*τ)| ≤ 800*e*Θ^5)
    (hN : |N-1| ≤ 800*e*Θ^5)
    (hratio : |r+Z₁ τ/Z τ| ≤ 10*(K*e*Θ^29))
    (hA : ∀ i j, |A i j-idealVelocityEntry (σ^2) i j| ≤ 3*e) :
    σ^2/2 ≤ velocityNumerator A P Q N r 1 (velocityThird P Q N r 1) := by
  let ρ := 800*e*Θ^5
  let η := K*e*Θ^29
  let j := 147*e*Θ^4+1600*e*Θ^5
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hΘpos : 0 < Θ := by linarith only [hΘ]
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hτ0 : 0 ≤ τ := by linarith only [hτ]
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hρ : ρ ≤ 1/2 := by
    have hp := scaled_power_le hΘ hK he (by decide : 5 ≤ 40)
    dsimp [ρ]
    nlinarith only [hp, hsmall]
  have hη : η ≤ 1/2 := by
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 29 ≤ 40))
      (mul_nonneg hK0 he)
    dsimp [η]
    nlinarith only [hp, hsmall]
  have ht2 : τ^2 ≤ Θ^2 := (sq_le_sq₀ hτ0 hΘ0).mpr hτΘ
  have hP₀ : |σ^2*τ^2| ≤ Θ^2 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg τ))]
    nlinarith only [mul_le_mul_of_nonneg_right hσ2 (sq_nonneg τ), ht2]
  have hQ₀ : |-2*σ^2*τ| ≤ 2*Θ^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg hτ0]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hσ2 hτ0, hτΘ, hΘ, sq_nonneg (Θ-1)]
  obtain ⟨_, hp, hq, hn, hw, _, _⟩ := ray_geometric_bounds (ε := 0) (U := r) (V := 1)
    hΘ hρ0 hρ hP₀ hQ₀ hP hQ hN
  have hβ : |σ^2| ≤ 1 := by simpa only [abs_of_nonneg (sq_nonneg σ)] using hσ2
  have hJ : |velocityNumerator A P Q N r 1 (velocityThird P Q N r 1)-
      ((σ^2*τ^2+σ^2)*1+(-2*σ^2*τ)*r)| ≤ j*(|r|+|1|) := by
    have hh := velocity_numerator_error hΘ hρ0 (show 0 ≤ 3*e by positivity)
      hβ hA hp hq hn hP hQ hN hw
    dsimp [j, ρ] at *
    nlinarith only [hh]
  have hslope := equation30_primary_logderivative_bound hσ hσsmall hZ hfluxZ hZ0 hZ₁0 τ hτ
  have hr₀ : |-Z₁ τ/Z τ| ≤ 4 := by simpa only [neg_div, abs_neg] using hslope
  have hr' : |r/1-(-Z₁ τ/Z τ)| ≤ 10*η := by
    simpa only [div_one, neg_div, sub_neg_eq_add] using hratio
  have herr := pressure_ratio_error hΘ hη0 hη hj (by norm_num : (0:ℝ) < 1) hQ₀ hr₀ hr' hJ
  simp only [div_one] at herr
  have herrorSmall : 10*j+20*Θ^2*η ≤ σ^2/2 := by
    have hp6 := scaled_power_le hΘ hK he (by decide : 6 ≤ 40)
    have hp7 := scaled_power_le hΘ hK he (by decide : 7 ≤ 40)
    have hp33 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 33 ≤ 40))
      (mul_nonneg hK0 he)
    have hs : (10*j+20*Θ^2*η)*Θ^2 ≤ 1/2 := by
      dsimp [j, η]
      nlinarith only [hp6, hp7, hp33, hsmall]
    have hστ : 1 ≤ σ^2*Θ^2 := by
      have hh := mul_le_mul hσΘ hσΘ (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ σ*Θ)
      nlinarith only [hh]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hΘpos)).mp
    nlinarith only [hs, hστ]
  have hZpos := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 τ hτ0
  have hnum := equation30_ideal_numerator_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 τ hτ0
  have hideal : σ^2 ≤ σ^2*τ^2+σ^2+(-2*σ^2*τ)*(-Z₁ τ/Z τ) := by
    apply (mul_le_mul_iff_right₀ hZpos).mp
    have hz : Z τ ≠ 0 := ne_of_gt hZpos
    have hid : (σ^2*τ^2+σ^2+(-2*σ^2*τ)*(-Z₁ τ/Z τ))*Z τ =
        (σ^2*τ^2+σ^2)*Z τ+2*σ^2*τ*Z₁ τ := by field_simp
    nlinarith only [hid, hnum]
  linarith only [(abs_le.mp herr).1, herrorSmall, hideal]

/-- Source (33), stated for the actual physical ray and velocity. -/
theorem physical_pressure_positive_order40 (M : Space →L[ℝ] Space) (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ σ Θ K e : ℝ} {Z Z₁ : ℝ → ℝ}
    (ha : 0 < a) (hs₀ : 0 < s₀) (hε : 0 < ε)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε τ 1)
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e)
    (hσΘ : 1 ≤ σ*Θ) (hτ : 1 ≤ τ) (hτΘ : τ ≤ Θ) (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ 800*e*Θ^5)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ 800*e*Θ^5)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5)
    (hratio : |scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1+Z₁ τ/Z τ|
      ≤ 10*(K*e*Θ^29))
    (hA : ∀ i j, |scaledAction M m v a ε (physicalTime t₀ a ε τ) i j-
      idealVelocityEntry (σ^2) i j| ≤ 3*e) :
    s₀*a*scaledVelocity m v w t₀ a ε τ 1*(σ^2/2) ≤
        ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ ∧
      0 < ⟪r (physicalTime t₀ a ε τ), M (w (physicalTime t₀ a ε τ))⟫_ℝ := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  have hp := scaled_power_le hΘ hK he (by decide : 5 ≤ 40)
  have hρ : 800*e*Θ^5 ≤ 1/2 := by nlinarith only [hp, hsmall]
  have hNne : R 2 ≠ 0 := by
    have hh := (abs_le.mp hN).1
    change -(800*e*Θ^5) ≤ R 2-1 at hh
    linarith only [hh, hρ]
  have hpair := scaled_pairing_zero m v r w (ne_of_gt hs₀) (ne_of_gt hε) hm hv hmv hrw
  have hthird := thirdRatio_from_pairing R V hNne (ne_of_gt hV) hpair
  have hj := controlled_pressure_ratio_lower hσ hσsmall hΘ hK he hσΘ hτ hτΘ hsmall
    hZ hfluxZ hZ0 hZ₁0 hP hQ hN hratio hA
  rw [← hthird] at hj
  have hid := physical_pressure_ratio M m v r w (ne_of_gt ha) (ne_of_gt hs₀) (ne_of_gt hε)
    hm hv hmv (ne_of_gt hV)
  rw [hid]
  have hc : 0 < s₀*a*V 1 := mul_pos (mul_pos hs₀ ha) hV
  exact ⟨mul_le_mul_of_nonneg_left hj hc.le, mul_pos hc (lt_of_lt_of_le (by positivity) hj)⟩

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalCompression.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! The source target-compression estimate for the actual next ray. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay EulerPacketFrameRenewal
  EulerPacketTargetCompression InnerProductSpace ContinuousLinearMap

theorem normalizedCompression_eq (M : Space →L[ℝ] Space) (m v r : ℝ → Space)
    {s₀ t₀ a ε τ : ℝ} (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hD : 0 < rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
      (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2)) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    normalizedCoupling M (r (physicalTime t₀ a ε τ)) (r (physicalTime t₀ a ε τ)) =
      quadraticForm3 (frameMatrix M (unit (m (physicalTime t₀ a ε τ)))
        (unit (v (physicalTime t₀ a ε τ)))) (R 0) (ε*R 1) (R 2)/rayDenominator ε (R 0) (R 1) (R 2) := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let p := unit (m (physicalTime t₀ a ε τ))
  let q := unit (v (physicalTime t₀ a ε τ))
  have hp : ⟪p,p⟫_ℝ = 1 := unit_inner_self hm
  have hq : ⟪q,q⟫_ℝ = 1 := unit_inner_self hv
  have hpq : ⟪p,q⟫_ℝ = 0 := unit_inner_zero hmv
  have hnum : ⟪r (physicalTime t₀ a ε τ),M (r (physicalTime t₀ a ε τ))⟫_ℝ =
      s₀^2*quadraticForm3 (frameMatrix M p q) (R 0) (ε*R 1) (R 2) := by
    have hf := frame_flux M p q (r (physicalTime t₀ a ε τ)) (r (physicalTime t₀ a ε τ)) hp hq hpq
    change (∑ i : Fin 3, movingRay m v r (physicalTime t₀ a ε τ) i*
      (∑ j : Fin 3, frameMatrix M p q i j*movingRay m v r (physicalTime t₀ a ε τ) j)) = _ at hf
    rw [← hf]
    simp_rw [← scaledRay_restore m v r hs₀ hε]
    norm_num [Fin.sum_univ_three, rayScale, quadraticForm3, Fin.ext_iff, R]
    ring
  have hnorm := scaledRay_norm_sq m v r hs₀ hε hm hv hmv
  have hden : ‖r (physicalTime t₀ a ε τ)‖*‖r (physicalTime t₀ a ε τ)‖ =
      s₀^2*rayDenominator ε (R 0) (R 1) (R 2) := by simpa only [pow_two] using hnorm
  rw [normalizedCoupling_eq, hnum, hden]
  have hDne := ne_of_gt hD
  dsimp only [R, p, q]
  field_simp

theorem physical_parent_compression (B M E : Space →L[ℝ] Space) (h : ℝ) (m v r : ℝ → Space)
    {s₀ t₀ a ε τ : ℝ} (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hD : 0 < rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
      (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2))
    (hparent : M = B+h • rankOne ℝ (unit (v (physicalTime t₀ a ε τ)))
      (unit (m (physicalTime t₀ a ε τ)))+E) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    normalizedCoupling M (r (physicalTime t₀ a ε τ)) (r (physicalTime t₀ a ε τ)) ≤
      h*ε*R 1*R 0/rayDenominator ε (R 0) (R 1) (R 2)+3*(‖B‖+‖E‖) := by
  have hp := unit_inner_self hm
  have hq := unit_inner_self hv
  have hpq := unit_inner_zero hmv
  rw [normalizedCompression_eq M m v r hs₀ hε hm hv hmv hD, hparent,
    frameMatrix_parent B E h _ _ hp hq hpq]
  apply parent_ray_compression hD
  intro i j
  exact (abs_add_le _ _).trans (add_le_add (frameMatrix_abs_le B _ _ hp hq hpq i j)
    (frameMatrix_abs_le E _ _ hp hq hpq i j))

theorem physical_target_compression (B M E : Space →L[ℝ] Space) (h : ℝ) (m v r : ℝ → Space)
    {s₀ t₀ a ε τ β Θ K e : ℝ} (hs₀ : s₀ ≠ 0) (hε : 0 < ε)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hparent : M = B+h • rankOne ℝ (unit (v (physicalTime t₀ a ε τ)))
      (unit (m (physicalTime t₀ a ε τ)))+E)
    (hβ : 0 < β) (hβupper : β ≤ 1) (hτ : 0 < τ) (hτΘ : τ ≤ Θ)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e) (hh : 0 ≤ h)
    (hsmall : 1000000*K*e*Θ^40 ≤ 1) (hscale : 1 ≤ β*τ^2)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0-β*τ^2| ≤ 800*e*Θ^5)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1+2*β*τ| ≤ 800*e*Θ^5)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5) :
    normalizedCoupling M (r (physicalTime t₀ a ε τ)) (r (physicalTime t₀ a ε τ)) ≤
      -(h*ε)/(10*τ)+3*(‖B‖+‖E‖) ∧
    (30*(‖B‖+‖E‖)*τ < h*ε →
      normalizedCoupling M (r (physicalTime t₀ a ε τ)) (r (physicalTime t₀ a ε τ)) < 0) := by
  have hs := target_compression_order40 hβ hβupper hτ hτΘ hΘ hK he hε.le hεe hh
    hsmall hscale hP hQ hN
  have hb := physical_parent_compression B M E h m v r hs₀ (ne_of_gt hε) hm hv hmv hs.1 hparent
  have hbound := hb.trans (add_le_add hs.2 (le_refl (3*(‖B‖+‖E‖))))
  refine ⟨hbound, ?_⟩
  intro hdom
  have hd : 3*(‖B‖+‖E‖) < h*ε/(10*τ) :=
    (lt_div_iff₀ (by positivity : 0 < 10*τ)).mpr (by nlinarith only [hdom])
  rw [neg_div] at hbound
  linarith only [hbound, hd]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketEarlyPhysical.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports and conditional simplifications
adapted for the Chaplygin project's Lean version. -/

/-!
Early physical amplitudes are exponentially small relative to the center
target amplitude.  The initial scalar slope cancels, including for
neighboring initial data controlled by the common reference.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketRay EulerPacketStage InnerProductSpace

theorem early_neighbor_state_bound {α : Type*} (center : α) (U V : α → ℝ → ℝ)
    {σ Θ T lam δ : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ) (hT : T ≤ Θ)
    (hTtarget : 1/σ ≤ T) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδsmall : 4*exp 6*δ ≤ 1)
    (hF : ∀ t, HasDerivAt F (F₁ t) t) (hZ : ∀ t, HasDerivAt Z (Z₁ t) t)
    (hfluxF : ∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
      (2*(1-σ^2*(σ^2*t^2))*F t) t)
    (hfluxZ : ∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (herror : ∀ ξ t, t ∈ Icc 0 T → |V ξ t-Z t|+|U ξ t+Z₁ t| ≤ δ*(1+lam)*F t) :
    0 < V center T ∧ ∀ ξ s, s ∈ Icc 0 1 →
      (|U ξ s|+|V ξ s|)/V center T ≤ 84*exp 9*Θ*exp (-(1/(4*σ))) := by
  have hcenter := early_forward_exponential_suppression hσ hσsmall hΘ hT hTtarget hlam hδ hδsmall
    hF hZ hfluxF hfluxZ hF0 hF₁0 hZ0 hZ₁0 (herror center)
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hTnot : ¬T ≤ 1 := by
    have hh := (div_le_iff₀ hσ).mp hTtarget
    nlinarith only [hh, hσ, hσsmall, hTpos]
  refine ⟨hcenter.1, ?_⟩
  intro ξ s hs
  let U' : ℝ → ℝ := fun t => if t ≤ 1 then U ξ t else U center t
  let V' : ℝ → ℝ := fun t => if t ≤ 1 then V ξ t else V center t
  have he : ∀ t ∈ Icc 0 T, |V' t-Z t|+|U' t+Z₁ t| ≤ δ*(1+lam)*F t := by
    intro t ht
    by_cases h : t ≤ 1
    · simpa only [U', V', if_pos h] using herror ξ t ht
    · simpa only [U', V', if_neg h] using herror center t ht
  have hh := early_forward_exponential_suppression hσ hσsmall hΘ hT hTtarget hlam hδ hδsmall
    hF hZ hfluxF hfluxZ hF0 hF₁0 hZ0 hZ₁0 he
  simpa only [U', V', if_pos hs.2, if_neg hTnot] using hh.2 s hs

/-- The early part of source (36) for actual Euclidean norm products.
The estimate is uniform over neighboring labels and over the nonnegative
initial slope of the common scalar reference. -/
theorem early_physical_size_suppression {α : Type*} (center : α)
    (m v : ℝ → Space) (r w : α → ℝ → Space)
    {s₀ t₀ a ε σ Θ T lam δ ρ : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ) (hT : T ≤ Θ)
    (hTtarget : 1/σ ≤ T) (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hδsmall : 4*exp 6*δ ≤ 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2)
    (hm : ∀ τ ∈ Icc 0 T, m (physicalTime t₀ a ε τ) ≠ 0)
    (hv : ∀ τ ∈ Icc 0 T, v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ∀ τ ∈ Icc 0 T, ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ∀ ξ τ, τ ∈ Icc 0 T → ⟪r ξ (physicalTime t₀ a ε τ),w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hP : ∀ ξ τ, τ ∈ Icc 0 T → |scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ ρ)
    (hQ : ∀ ξ τ, τ ∈ Icc 0 T → |scaledRay m v (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ ρ)
    (hN : ∀ ξ τ, τ ∈ Icc 0 T → |scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1| ≤ ρ)
    (hF : ∀ t, HasDerivAt F (F₁ t) t) (hZ : ∀ t, HasDerivAt Z (Z₁ t) t)
    (hfluxF : ∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
      (2*(1-σ^2*(σ^2*t^2))*F t) t)
    (hfluxZ : ∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (herror : ∀ ξ τ, τ ∈ Icc 0 T →
      |scaledVelocity m v (w ξ) t₀ a ε τ 1-Z τ|+
        |scaledVelocity m v (w ξ) t₀ a ε τ 0+Z₁ τ| ≤ δ*(1+lam)*F τ) :
    0 < ‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖ ∧
    ∀ ξ τ, τ ∈ Icc 0 1 →
      (‖r ξ (physicalTime t₀ a ε τ)‖*‖w ξ (physicalTime t₀ a ε τ)‖)/
          (‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖) ≤
        8232*exp 9*Θ^5*exp (-(1/(4*σ))) := by
  have hstate := early_neighbor_state_bound center
    (fun ξ τ => scaledVelocity m v (w ξ) t₀ a ε τ 0)
    (fun ξ τ => scaledVelocity m v (w ξ) t₀ a ε τ 1)
    hσ hσsmall hΘ hT hTtarget hlam hδ hδsmall hF hZ hfluxF hfluxZ hF0 hF₁0 hZ0 hZ₁0 herror
  have hTpos : 0 < T := lt_of_lt_of_le (by positivity : 0 < 1/σ) hTtarget
  have hT1 : 1 ≤ T := by
    have hh := (div_le_iff₀ hσ).mp hTtarget
    nlinarith only [hh, hσ, hσsmall, hTpos]
  have hTT : T ∈ Icc 0 T := ⟨hTpos.le, le_rfl⟩
  have hNt : 1/2 ≤ scaledRay m v (r center) s₀ t₀ a ε T 2 := by
    have hh := (abs_le.mp (hN center T hTT)).1
    linarith only [hh, hρ]
  have htarget := physical_size_ge_second m v (r center) (w center) hs₀ (ne_of_gt hε)
    (hm T hTT) (hv T hTT) (hmv T hTT) hNt hstate.1.le
  have htargetpos : 0 < ‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖ :=
    lt_of_lt_of_le (div_pos (mul_pos hs₀ hstate.1) (by norm_num)) htarget
  refine ⟨htargetpos, ?_⟩
  intro ξ τ hτ
  have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans hT1⟩
  have hΘ2 : 1 ≤ Θ^2 := one_le_pow₀ hΘ
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hτ2 : τ^2 ≤ 1 := by nlinarith only [hτ.1, hτ.2]
  have hP₀ : |σ^2*τ^2| ≤ Θ^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ σ^2*τ^2)]
    have hh := mul_le_mul hσ2 hτ2 (sq_nonneg τ) (by norm_num : (0:ℝ) ≤ 1)
    nlinarith only [hh, hΘ2]
  have hQ₀ : |-2*σ^2*τ| ≤ 2*Θ^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg hτ.1]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hh := mul_le_mul hσ2 hτ.2 hτ.1 (by norm_num : (0:ℝ) ≤ 1)
    nlinarith only [hh, hΘ2]
  have hupper := physical_size_le_scaled_state m v (r ξ) (w ξ) hs₀ hε hε1
    (hm τ hτT) (hv τ hτT) (hmv τ hτT) (hrw ξ τ hτT) hΘ hρ0 hρ hP₀ hQ₀
    (hP ξ τ hτT) (hQ ξ τ hτT) (hN ξ τ hτT)
  have hstates := (div_le_iff₀ hstate.1).mp (hstate.2 ξ τ hτ)
  have hs := mul_le_mul_of_nonneg_left hstates (show 0 ≤ 49*s₀*Θ^4 by positivity)
  have ht := mul_le_mul_of_nonneg_left htarget
    (show 0 ≤ 8232*exp 9*Θ^5*exp (-(1/(4*σ))) by positivity)
  apply (div_le_iff₀ htargetpos).mpr
  nlinarith only [hupper, hs, ht]

end EulerPacketMovingFrame

end
