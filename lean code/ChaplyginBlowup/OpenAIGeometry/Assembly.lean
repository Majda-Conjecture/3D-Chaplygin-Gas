import ChaplyginBlowup.OpenAIGeometry.Foundation
import ChaplyginBlowup.OpenAIGeometry.Comparison
import ChaplyginBlowup.OpenAIGeometry.PhysicalBounds
import ChaplyginBlowup.OpenAIGeometry.RescaledSystem

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketReferenceRatio.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Relative growth of the primary scalar reference dominates zero slope. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketGrowth

theorem equation30_slope_ratio_dominates
    {σ lam s t : ℝ} {F F₁ Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hlam : 0 ≤ lam)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (F₁ x) x)
    (hZ : ∀ x, 0 ≤ x → HasDerivAt Z (Z₁ x) x)
    (hfluxF : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*F₁ u)
      (2*(1-σ^2*(σ^2*x^2))*F x) x)
    (hfluxZ : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*Z₁ u)
      (2*(1-σ^2*(σ^2*x^2))*Z x) x)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    F t/F s ≤ Z t/Z s := by
  have hFp := equation30_global_positive hσ hσsmall hF hfluxF hF0 (by rw [hF₁0])
  have hZp := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 (by rw [hZ₁0]; exact hlam)
  have ht : 0 ≤ t := hs.trans hst
  let D : ℝ → ℝ := fun x => 1+(σ^2*x^2)^2
  have hquotient : ∀ x ∈ Icc 0 t,
      HasDerivAt (fun u => Z u/F u) (lam/(D x*(F x)^2)) x := by
    have hh := quotient_derivative_of_flux
      (D := D) (c := fun x => 2*(1-σ^2*(σ^2*x^2)))
      (fun x (hx : x ∈ Icc 0 t) => hF x hx.1)
      (fun x hx => hZ x hx.1) (fun x hx => hfluxF x hx.1) (fun x hx => hfluxZ x hx.1)
      (fun _ _ => by dsimp [D]; positivity)
      (fun x hx => ne_of_gt (hFp x hx.1))
    intro x hx
    simpa only [hF0, hF₁0, hZ₁0, D, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul,
      add_zero, one_mul, sub_zero] using hh x hx
  have hmono : MonotoneOn (fun x => Z x/F x) (Icc 0 t) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) t)
      (fun x hx => (hquotient x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hquotient x (interior_subset hx)).hasDerivWithinAt)
    intro x _
    exact div_nonneg hlam (by dsimp [D]; positivity)
  have hr := hmono ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst
  have hp := (div_le_div_iff₀ (hFp s hs) (hFp t ht)).mp hr
  apply (div_le_div_iff₀ (hFp s hs) (hZp s hs)).mpr
  nlinarith only [hp]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketVelocityPropagator.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Relative propagator estimates on arbitrary subintervals for actual velocity states. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketBridge EulerPacketPerturbation EulerClosedIntervalDerivativeExtension

theorem velocity_propagator_bound
    {σ Θ s t δ : ℝ} {F F₁ G G₁ U U₁ V V₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Θ) (hδ : 0 ≤ δ)
    (hsmall : 20*Θ^8*δ*(t-s) ≤ 1/2)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (F₁ x) x)
    (hG : ∀ x, 0 ≤ x → HasDerivAt G (G₁ x) x)
    (hfluxF : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*F₁ u)
      (2*(1-σ^2*(σ^2*x^2))*F x) x)
    (hfluxG : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*G₁ u)
      (2*(1-σ^2*(σ^2*x^2))*G x) x)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
    (hU : ∀ x ∈ Icc s t, HasDerivAt U (U₁ x) x)
    (hV : ∀ x ∈ Icc s t, HasDerivAt V (V₁ x) x)
    (hU₁c : ContinuousOn U₁ (Icc s t)) (hV₁c : ContinuousOn V₁ (Icc s t))
    (herror : ∀ x ∈ Icc s t,
      |U₁ x-idealVelocityFirst (σ^2) x (U x) (V x)|+|V₁ x+U x| ≤ δ*(|U x|+|V x|)) :
    |U t|+|V t| ≤ 40*Θ^8*(F t/F s)*(|U s|+|V s|) := by
  let f : ℝ → ℝ := fun x => V₁ x+U x
  let g : ℝ → ℝ := fun x => -U₁ x+idealVelocityFirst (σ^2) x (U x) (V x)
  have hUc : ContinuousOn U (Icc s t) := fun x hx => (hU x hx).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc s t) := fun x hx => (hV x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc s t) := hV₁c.add hUc
  have hgc : ContinuousOn g (Icc s t) := hU₁c.neg.add (continuousOn_idealVelocityFirst hUc hVc)
  have hY : ∀ x ∈ Icc s t, HasDerivAt V (-U x+f x) x := by
    intro x hx
    exact (velocity_scalar_flux (β := σ^2) (hU x hx) (hV x hx)).1
  have hfluxY : ∀ x ∈ Icc s t, HasDerivAt (fun u => (1+(σ^2*u^2)^2)*(-U u))
      (2*(1-σ^2*(σ^2*x^2))*V x+(1+(σ^2*x^2)^2)*g x) x := by
    intro x hx
    exact (velocity_scalar_flux (β := σ^2) (hU x hx) (hV x hx)).2
  have hforcing : ∀ x ∈ Icc s t, |f x|+|g x| ≤ δ*(|V x|+|-U x|) := by
    intro x hx
    have hg : |g x| = |U₁ x-idealVelocityFirst (σ^2) x (U x) (V x)| := by
      dsimp [g]
      rw [neg_add_eq_sub, abs_sub_comm]
    rw [hg, abs_neg]
    dsimp [f]
    linarith only [herror x hx]
  have hb := equation30_perturbed_bound hσ hσsmall hΘ hs hst ht hδ hsmall
    hF hG hfluxF hfluxG hF0 hF₁0 hG₁0 hY hfluxY hfc hgc hforcing t ⟨hst, le_rfl⟩
  simpa only [abs_neg, add_comm] using hb

theorem velocity_propagator_bound_within
    {σ Θ T e : ℝ} {F F₁ G G₁ U U₁ V V₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hsmall : 40*e*Θ^21 ≤ 1)
    (hF : ∀ x, 0 ≤ x → HasDerivAt F (F₁ x) x)
    (hG : ∀ x, 0 ≤ x → HasDerivAt G (G₁ x) x)
    (hfluxF : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*F₁ u)
      (2*(1-σ^2*(σ^2*x^2))*F x) x)
    (hfluxG : ∀ x, 0 ≤ x → HasDerivAt (fun u => (1+(σ^2*u^2)^2)*G₁ u)
      (2*(1-σ^2*(σ^2*x^2))*G x) x)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
    (hU : ∀ x ∈ Icc 0 T, HasDerivWithinAt U (U₁ x) (Icc 0 T) x)
    (hV : ∀ x ∈ Icc 0 T, HasDerivWithinAt V (V₁ x) (Icc 0 T) x)
    (hU₁c : ContinuousOn U₁ (Icc 0 T)) (hV₁c : ContinuousOn V₁ (Icc 0 T))
    (herror : ∀ x ∈ Icc 0 T,
      |U₁ x-idealVelocityFirst (σ^2) x (U x) (V x)|+|V₁ x+U x| ≤ (e*Θ^12)*(|U x|+|V x|)) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      |U t|+|V t| ≤ 40*Θ^8*(F t/F s)*(|U s|+|V s|) := by
  obtain ⟨U', hUeq, hU'⟩ := exists_extension hT0 hU
  obtain ⟨V', hVeq, hV'⟩ := exists_extension hT0 hV
  intro s t hs hst ht
  have hsub : Icc s t ⊆ Icc 0 T := fun x hx => ⟨hs.trans hx.1, hx.2.trans ht⟩
  have hδ : 0 ≤ e*Θ^12 := by positivity
  have hspan : t-s ≤ Θ := by linarith only [ht, hT, hs]
  have hsmall' : 20*Θ^8*(e*Θ^12)*(t-s) ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left hspan (show 0 ≤ 20*e*Θ^20 by positivity)
    nlinarith only [hh, hsmall]
  have he' : ∀ x ∈ Icc s t,
      |U₁ x-idealVelocityFirst (σ^2) x (U' x) (V' x)|+|V₁ x+U' x| ≤
        (e*Θ^12)*(|U' x|+|V' x|) := by
    intro x hx
    simpa only [hUeq (hsub hx), hVeq (hsub hx)] using herror x (hsub hx)
  have hb := velocity_propagator_bound hσ hσsmall hΘ hs hst (ht.trans hT) hδ hsmall'
    hF hG hfluxF hfluxG hF0 hF₁0 hG₁0 (fun x hx => hU' x (hsub hx))
    (fun x hx => hV' x (hsub hx)) (hU₁c.mono hsub) (hV₁c.mono hsub) he'
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  simpa only [hUeq htT, hVeq htT, hUeq hsT, hVeq hsT] using hb

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketControlledPropagator.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! The actual controlled velocity system has polynomial relative propagation. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketBridge EulerPacketExistence

/-- No initial velocity restriction is imposed.  The reference can have
any nonnegative initial slope, and the bound retains its ratio. -/
theorem controlled_velocity_propagator_within
    {σ Θ T e ε : ℝ} {Z Z₁ U V P Q N : ℝ → ℝ}
    {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hsmall : 8000000*e*Θ^21 ≤ 1)
    (hRc : ∀ i j, ContinuousOn (fun t => R t i j) (Icc 0 T))
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (R t 0 0*P t+R t 0 1*Q t+R t 0 2*N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (R t 1 0*P t+R t 1 1*Q t+R t 1 2*N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (R t 2 0*P t+R t 2 1*Q t+R t 2 2*N t) (Icc 0 T) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U
      (velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      (velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j-idealRayEntry (σ^2) i j| ≤ 4*e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j-idealVelocityEntry (σ^2) i j| ≤ 3*e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ j,
      |C t 0 j-idealUnprojectedEntry 0 j| ≤ 5*e ∧
      |C t 1 j-idealUnprojectedEntry 1 j| ≤ 5*e)
    (hrayInitial : norm3 (P 0) (Q 0) (N 0-1) ≤ e)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      |U t|+|V t| ≤ 40*Θ^8*(Z t/Z s)*(|U s|+|V s|) := by
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  obtain ⟨F, F₁, G, G₁, hF0, hF₁0, _, hG₁0, hF, hG, hfluxF, hfluxG⟩ :=
    equation30_exists_fundamental_system (sq_nonneg σ) hσ2
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hgeom : 10000*e*Θ^5 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 21)) he
    nlinarith only [hsmall, hh, mul_nonneg he (pow_nonneg hΘ0 21)]
  have hcontrol := ray_controlled_velocity_error_within (sq_nonneg σ) hσ2 hΘ hT0 hT
    he hε hεe hgeom hRc hP hQ hN hRclose hAclose hCclose hrayInitial
  have hPc : ContinuousOn P (Icc 0 T) := fun t ht => (hP t ht).continuousWithinAt
  have hQc : ContinuousOn Q (Icc 0 T) := fun t ht => (hQ t ht).continuousWithinAt
  have hNc : ContinuousOn N (Icc 0 T) := fun t ht => (hN t ht).continuousWithinAt
  have hUc : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 T) := fun t ht => (hV t ht).continuousWithinAt
  have hNne : ∀ t ∈ Icc 0 T, N t ≠ 0 := by
    intro t ht
    linarith only [(hcontrol t ht).1.2]
  obtain ⟨hU₁c, hV₁c⟩ := continuousOn_velocity_rhs (ε := ε) hAc hCc hPc hQc hNc hUc hVc hNne
  have hs : 40*(200000*e)*Θ^21 ≤ 1 := by nlinarith only [hsmall]
  have hprop := velocity_propagator_bound_within hσ hσsmall hΘ hT0 hT
    (show 0 ≤ 200000*e by positivity) hs (fun t _ => hF t) (fun t _ => hG t)
    (fun t _ => hfluxF t) (fun t _ => hfluxG t) hF0 hF₁0 hG₁0 hU hV hU₁c hV₁c
    (fun t ht => (hcontrol t ht).2 (U t) (V t))
  intro s t hstart hst ht
  have hratio := equation30_slope_ratio_dominates hσ hσsmall hZ₁0
    (fun x _ => hF x) hZ (fun x _ => hfluxF x) hfluxZ hF0 hF₁0 hZ0 rfl hstart hst
  have hcompare := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (show 0 ≤ 40*Θ^8 by positivity))
    (add_nonneg (abs_nonneg (U s)) (abs_nonneg (V s)))
  exact (hprop s t hstart hst ht).trans hcompare

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketTangentNorm.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Polynomial conversion between physical tangent vectors and the two-state system. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace

theorem scaled_pair_le_physical_norm (m v w : ℝ → Space) {t₀ a ε τ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    |scaledVelocity m v w t₀ a ε τ 0|+|scaledVelocity m v w t₀ a ε τ 1| ≤
      (2/ε)*‖w (physicalTime t₀ a ε τ)‖ := by
  have hU := frame_coordinate_abs_le_norm (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (w (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) 0
  have hV := frame_coordinate_abs_le_norm (unit (m (physicalTime t₀ a ε τ)))
    (unit (v (physicalTime t₀ a ε τ))) (w (physicalTime t₀ a ε τ))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) 1
  change |movingVelocity m v w (physicalTime t₀ a ε τ) 0| ≤ _ at hU
  change |movingVelocity m v w (physicalTime t₀ a ε τ) 1| ≤ _ at hV
  rw [← scaledVelocity_restore m v w (ne_of_gt hε) 0] at hU
  rw [← scaledVelocity_restore m v w (ne_of_gt hε) 1] at hV
  norm_num [velocityScale, Fin.ext_iff, abs_mul, abs_of_pos hε] at hU hV
  have hεV := mul_le_mul_of_nonneg_left hV hε.le
  have hεnorm := mul_le_mul_of_nonneg_right hε1 (norm_nonneg (w (physicalTime t₀ a ε τ)))
  have hh : |scaledVelocity m v w t₀ a ε τ 0|+|scaledVelocity m v w t₀ a ε τ 1| ≤
      (2*‖w (physicalTime t₀ a ε τ)‖)/ε := by
    apply (le_div_iff₀ hε).mpr
    nlinarith only [hU, hεV, hεnorm]
  convert! hh using 1
  ring

theorem physical_velocity_le_scaled_state (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ Θ ρ P₀ Q₀ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hΘ : 1 ≤ Θ) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1/2)
    (hP₀ : |P₀| ≤ Θ^2) (hQ₀ : |Q₀| ≤ 2*Θ^2)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0-P₀| ≤ ρ)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1-Q₀| ≤ ρ)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2-1| ≤ ρ) :
    ‖w (physicalTime t₀ a ε τ)‖ ≤
      7*Θ^2*(|scaledVelocity m v w t₀ a ε τ 0|+|scaledVelocity m v w t₀ a ε τ 1|) := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  have hpair := scaled_pairing_zero m v r w hs₀ (ne_of_gt hε) hm hv hmv hrw
  obtain ⟨hn, _, _, _, hw, _, _⟩ := ray_geometric_bounds (ε := ε) (U := V 0) (V := V 1)
    hΘ hρ0 hρ hP₀ hQ₀ hP hQ hN
  have hNne : R 2 ≠ 0 := by linarith only [hn]
  have hthird := thirdVelocity_of_pairing R V hNne hpair
  rw [← hthird] at hw
  have hΘ2 : 1 ≤ Θ^2 := one_le_pow₀ hΘ
  have hV : norm3 (V 0) (V 1) (V 2) ≤ 7*Θ^2*(|V 0|+|V 1|) := by
    dsimp [norm3]
    have ht := mul_le_mul_of_nonneg_right hΘ2 (add_nonneg (abs_nonneg (V 0)) (abs_nonneg (V 1)))
    nlinarith only [hw, ht]
  exact (scaledVelocity_norm_le_norm3 m v w hε hε1 hm hv hmv).trans hV

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalPropagator.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The arbitrary physical tangent propagator has polynomial loss relative to
the actual primary scalar profile.  All scaled coefficients and tangency
properties are derived from the physical ODEs and parent decomposition.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketStage EulerPacketPerturbation InnerProductSpace ContinuousLinearMap

theorem physical_tangent_propagator
    {B B₁ M E : ℝ → Space →L[ℝ] Space} {m v r w : ℝ → Space}
    {c s₀ t₀ a ε σ Θ T G d : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0)
    (hsmall : 8000000*(16*(ε*Θ*(4*G)^2+d))*Θ^21 ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hMc : ContinuousOn M S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t)+
      (2*⟪m t,(B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t)
    (hrd : ∀ t ∈ S, HasDerivWithinAt r (-(M t).adjoint (r t)) S t)
    (hwd : ∀ t ∈ S, HasDerivWithinAt w (-(M t) (w t)+
      (2*⟪r t,(M t) (w t)⟫_ℝ/‖r t‖^2) • r t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t,v t⟫_ℝ = 0) (hrw0 : ⟪r t₀,w t₀⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G^2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hparent : ∀ t ∈ S, M t = B t+
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t))+E t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a*σ^2)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a/ε^2)
    (hrInitial : norm3 (scaledRay m v r s₀ t₀ a ε 0 0) (scaledRay m v r s₀ t₀ a ε 0 1)
      (scaledRay m v r s₀ t₀ a ε 0 2-1) ≤ 16*(ε*Θ*(4*G)^2+d))
    {Z Z₁ : ℝ → ℝ}
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    ContinuousOn Z (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, 0 < Z t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
        ‖w (physicalTime t₀ a ε t)‖ ≤
          (560*Θ^10/ε)*(Z t/Z s)*‖w (physicalTime t₀ a ε s)‖ := by
  let e := 16*(ε*Θ*(4*G)^2+d)
  let Rp := scaledRay m v r s₀ t₀ a ε
  let Vp := scaledVelocity m v w t₀ a ε
  let Mf := rescaledFrame M m v t₀ a ε
  let Bf := rescaledFrame B m v t₀ a ε
  let Rmat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ => scaledRayEntry a ε (Mf τ) (frameSkew (Bf τ))
  let Amat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ => scaledVelocityEntry a ε (Mf τ)
  let Cmat : ℝ → Fin 3 → Fin 3 → ℝ := fun τ =>
    scaledVelocityEntry a ε (fun i j => Mf τ i j+frameSkew (Bf τ) i j)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hΘ0 : 0 ≤ Θ := by linarith
  change 8000000*e*Θ^21 ≤ 1 at hsmall
  have heΘ : e ≤ e*Θ^21 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^21) he
  have heSmall : e ≤ 1 := by nlinarith only [hsmall, heΘ, he]
  have hpow : e*Θ^5 ≤ e*Θ^21 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 21)) he
  have hsmallRay : 400*(4*e)*Θ^5 ≤ 1 := by
    nlinarith only [hsmall, hpow, mul_nonneg he (pow_nonneg hΘ0 5)]
  have ha0 : 0 < a := by linarith
  have hσsq : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have herr := physical_matrix_errors ha hε hΘ hG hd heSmall hmap hBd hmd hvd hm0 hv0 hmv
    hB hB₁ hE hparent hb0 hk0 hh0
  have hsub : Icc (0:ℝ) T ⊆ Icc 0 Θ := fun _ ht => ⟨ht.1, ht.2.trans hT⟩
  have hmapT : MapsTo (physicalTime t₀ a ε) (Icc 0 T) S := fun _ ht => hmap (hsub ht)
  have hMf : ∀ i j, ContinuousOn (fun τ => Mf τ i j) (Icc 0 T) :=
    rescaledFrame_continuousOn B M hmapT hMc hmd hvd hm0 hv0 hmv
  have hBf : ∀ i j, ContinuousOn (fun τ => Bf τ i j) (Icc 0 T) :=
    rescaledFrame_continuousOn B B hmapT (fun t ht => (hBd t ht).continuousWithinAt)
      hmd hvd hm0 hv0 hmv
  have hSf := frameSkew_continuousOn hBf
  have hRmc : ∀ i j, ContinuousOn (fun τ => Rmat τ i j) (Icc 0 T) :=
    scaledRayEntry_continuousOn a ε hMf hSf
  have hAmc : ∀ i j, ContinuousOn (fun τ => Amat τ i j) (Icc 0 T) :=
    scaledVelocityEntry_continuousOn a ε hMf
  have hCmc : ∀ i j, ContinuousOn (fun τ => Cmat τ i j) (Icc 0 T) :=
    scaledVelocityEntry_continuousOn a ε (fun i j => (hMf i j).add (hSf i j))
  have hRode : ∀ i τ, τ ∈ Icc 0 T → HasDerivWithinAt (fun s => Rp s i)
      (∑ j : Fin 3, Rmat τ i j*Rp τ j) (Icc 0 T) τ := by
    intro i τ hτ
    have ht := hmapT hτ
    exact scaledRay_hasDerivWithinAt (B (physicalTime t₀ a ε τ)) (M (physicalTime t₀ a ε τ))
      (ne_of_gt ha0) (ne_of_gt hε) hs₀ hmapT (hmd _ ht) (hvd _ ht) (hrd _ ht)
      (hm0 _ ht) (hv0 _ ht) (hmv _ ht) i
  have hP : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s => Rp s 0)
      (Rmat τ 0 0*Rp τ 0+Rmat τ 0 1*Rp τ 1+Rmat τ 0 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa only [Fin.sum_univ_three] using hRode 0 τ hτ
  have hQ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s => Rp s 1)
      (Rmat τ 1 0*Rp τ 0+Rmat τ 1 1*Rp τ 1+Rmat τ 1 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa only [Fin.sum_univ_three] using hRode 1 τ hτ
  have hN : ∀ τ ∈ Icc 0 T, HasDerivWithinAt (fun s => Rp s 2)
      (Rmat τ 2 0*Rp τ 0+Rmat τ 2 1*Rp τ 1+Rmat τ 2 2*Rp τ 2) (Icc 0 T) τ := by
    intro τ hτ
    simpa only [Fin.sum_univ_three] using hRode 2 τ hτ
  have hRclose : ∀ τ ∈ Icc 0 T, ∀ i j, |Rmat τ i j-idealRayEntry (σ^2) i j| ≤ 4*e :=
    fun τ hτ => (herr.2 τ (hsub hτ)).1
  have hnear := ray_closeness_within (sq_nonneg σ) hσsq hΘ hT0 hT
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) he) hsmallRay hRmc hP hQ hN hRclose
    (hrInitial.trans (show e ≤ 4*e by linarith))
  have hrnonzero : ∀ τ ∈ Icc 0 T, r (physicalTime t₀ a ε τ) ≠ 0 := by
    intro τ hτ hzero
    have hNne : Rp τ 2 ≠ 0 := by linarith only [(hnear τ hτ).2]
    apply hNne
    simp only [Rp, scaledRay, movingRay, hzero, inner_zero_right, zero_div]
  have hpair := rescaled_tangentPairing_zero M hmapT hrd hwd hrnonzero hrw0
  have hUV : ∀ τ ∈ Icc 0 T,
      HasDerivWithinAt (fun s => Vp s 0)
        (velocityFirstRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1)) (Icc 0 T) τ ∧
      HasDerivWithinAt (fun s => Vp s 1)
        (velocitySecondRhs (Amat τ) (Cmat τ) ε (Rp τ 0) (Rp τ 1) (Rp τ 2) (Vp τ 0) (Vp τ 1)) (Icc 0 T) τ := by
    intro τ hτ
    have ht := hmapT hτ
    have hNne : Rp τ 2 ≠ 0 := by linarith only [(hnear τ hτ).2]
    exact scaledVelocity_firstTwo_hasDerivWithinAt (B (physicalTime t₀ a ε τ))
      (M (physicalTime t₀ a ε τ)) (ne_of_gt ha0) (ne_of_gt hε) hs₀ hmapT
      (hmd _ ht) (hvd _ ht) (hwd _ ht) (hm0 _ ht) (hv0 _ ht) (hmv _ ht)
      (hrnonzero τ hτ) (hpair τ hτ) hNne
  have hprop := controlled_velocity_propagator_within hσ hσsmall hΘ hT0 hT he hε.le herr.1 hsmall
    hRmc hAmc hCmc hP hQ hN (fun τ hτ => (hUV τ hτ).1) (fun τ hτ => (hUV τ hτ).2)
    hRclose (fun τ hτ => (herr.2 τ (hsub hτ)).2.1) (fun τ hτ => (herr.2 τ (hsub hτ)).2.2)
    hrInitial hZ hfluxZ hZ0 hZ₁0
  have hZpos := EulerPacketGrowth.equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  refine ⟨(fun τ hτ => (hZ τ hτ.1).continuousAt.continuousWithinAt),
    (fun τ hτ => hZpos τ hτ.1), ?_⟩
  intro s t hs hst ht
  have hsT : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have htimeS := hmapT hsT
  have htimeT := hmapT htT
  have hε1 : ε ≤ 1 := herr.1.trans heSmall
  have hρ0 : 0 ≤ 800*e*Θ^5 := by positivity
  have hρ : 800*e*Θ^5 ≤ 1/2 := by
    nlinarith only [hsmall, hpow, mul_nonneg he (pow_nonneg hΘ0 5)]
  have hrt : norm3 (Rp t 0-σ^2*t^2) (Rp t 1+2*σ^2*t) (Rp t 2-1) ≤ 800*e*Θ^5 := by
    nlinarith only [(hnear t htT).1]
  have hPt : |Rp t 0-σ^2*t^2| ≤ 800*e*Θ^5 := by
    dsimp [norm3] at hrt
    linarith only [hrt, abs_nonneg (Rp t 1+2*σ^2*t), abs_nonneg (Rp t 2-1)]
  have hQt : |Rp t 1-(-2*σ^2*t)| ≤ 800*e*Θ^5 := by
    rw [show Rp t 1-(-2*σ^2*t) = Rp t 1+2*σ^2*t by ring]
    dsimp [norm3] at hrt
    linarith only [hrt, abs_nonneg (Rp t 0-σ^2*t^2), abs_nonneg (Rp t 2-1)]
  have hNt : |Rp t 2-1| ≤ 800*e*Θ^5 := by
    dsimp [norm3] at hrt
    linarith only [hrt, abs_nonneg (Rp t 0-σ^2*t^2), abs_nonneg (Rp t 1+2*σ^2*t)]
  have htΘ : t ≤ Θ := ht.trans hT
  have ht2 : t^2 ≤ Θ^2 := (sq_le_sq₀ htT.1 hΘ0).mpr htΘ
  have hP₀ : |σ^2*t^2| ≤ Θ^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ σ^2*t^2)]
    nlinarith only [mul_le_mul_of_nonneg_right hσsq (sq_nonneg t), ht2]
  have hQ₀ : |-2*σ^2*t| ≤ 2*Θ^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg htT.1]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hσsq htT.1, htΘ, hΘ, sq_nonneg (Θ-1)]
  have hfinish := physical_velocity_le_scaled_state m v r w hs₀ hε hε1
    (hm0 _ htimeT) (hv0 _ htimeT) (hmv _ htimeT) (hpair t htT) hΘ hρ0 hρ hP₀ hQ₀ hPt hQt hNt
  have hstart := scaled_pair_le_physical_norm m v w hε hε1 (hm0 _ htimeS) (hv0 _ htimeS) (hmv _ htimeS)
  have hratio : 0 ≤ Z t/Z s := div_nonneg (hZpos t htT.1).le (hZpos s hs).le
  have h1 := mul_le_mul_of_nonneg_left (hprop s t hs hst ht) (show 0 ≤ 7*Θ^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hstart (show 0 ≤ 280*Θ^10*(Z t/Z s) by positivity)
  calc
    _ ≤ 7*Θ^2*(|Vp t 0|+|Vp t 1|) := hfinish
    _ ≤ 7*Θ^2*(40*Θ^8*(Z t/Z s)*(|Vp s 0|+|Vp s 1|)) := h1
    _ = 280*Θ^10*(Z t/Z s)*(|Vp s 0|+|Vp s 1|) := by ring
    _ ≤ 280*Θ^10*(Z t/Z s)*((2/ε)*‖w (physicalTime t₀ a ε s)‖) := h2
    _ = _ := by ring

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPropagationTime.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Exact transfer of relative propagation to physical time and its actual profile. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set

def scaledTime (t₀ a ε t : ℝ) : ℝ := (a/ε)*(t-t₀)

def physicalProfile (Z : ℝ → ℝ) (t₀ a ε t : ℝ) : ℝ := Z (scaledTime t₀ a ε t)

theorem physicalTime_scaledTime {t₀ a ε t : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    physicalTime t₀ a ε (scaledTime t₀ a ε t) = t := by
  unfold physicalTime scaledTime
  field_simp
  ring

theorem scaledTime_physicalTime {t₀ a ε τ : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    scaledTime t₀ a ε (physicalTime t₀ a ε τ) = τ := by
  unfold physicalTime scaledTime
  field_simp
  ring

theorem scaledTime_strictMono {t₀ a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    StrictMono (scaledTime t₀ a ε) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hst t₀) (div_pos ha hε)

theorem scaledTime_mem {t₀ a ε T t : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (ht : t ∈ Icc t₀ (physicalTime t₀ a ε T)) :
    scaledTime t₀ a ε t ∈ Icc 0 T := by
  have hm := (scaledTime_strictMono (t₀ := t₀) ha hε).monotone
  have hl := hm ht.1
  have hr := hm ht.2
  simp only [scaledTime, sub_self, mul_zero] at hl
  rw [scaledTime_physicalTime (ne_of_gt ha) (ne_of_gt hε)] at hr
  exact ⟨hl, hr⟩

theorem physicalProfile_continuousOn {Z : ℝ → ℝ} {t₀ a ε T : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hZ : ContinuousOn Z (Icc 0 T)) :
    ContinuousOn (physicalProfile Z t₀ a ε) (Icc t₀ (physicalTime t₀ a ε T)) := by
  apply hZ.comp
  · unfold scaledTime
    fun_prop
  · intro t ht
    exact scaledTime_mem ha hε ht

theorem physicalProfile_positive {Z : ℝ → ℝ} {t₀ a ε T : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hZ : ∀ t ∈ Icc 0 T, 0 < Z t) :
    ∀ t ∈ Icc t₀ (physicalTime t₀ a ε T), 0 < physicalProfile Z t₀ a ε t := by
  intro t ht
  exact hZ _ (scaledTime_mem ha hε ht)

/-- This is only the exact change of the time variable in an already
proved propagator estimate; its profile ratio is preserved. -/
theorem physical_propagation_of_scaled {E : Type*} [NormedAddCommGroup E]
    (w : ℝ → E) (Z : ℝ → ℝ) {t₀ a ε T C : ℝ}
    (ha : 0 < a) (hε : 0 < ε)
    (hbound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖w (physicalTime t₀ a ε t)‖ ≤ C*(Z t/Z s)*‖w (physicalTime t₀ a ε s)‖) :
    ∀ s t, s ∈ Icc t₀ (physicalTime t₀ a ε T) →
      t ∈ Icc t₀ (physicalTime t₀ a ε T) → s ≤ t →
      ‖w t‖ ≤ C*(physicalProfile Z t₀ a ε t/physicalProfile Z t₀ a ε s)*‖w s‖ := by
  intro s t hs ht hst
  have hs' := scaledTime_mem ha hε hs
  have ht' := scaledTime_mem ha hε ht
  have hst' := (scaledTime_strictMono (t₀ := t₀) ha hε).monotone hst
  have h := hbound _ _ hs'.1 hst' ht'.2
  simpa only [physicalTime_scaledTime (ne_of_gt ha) (ne_of_gt hε), physicalProfile] using h

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketGeometryAssembly.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
One geometric stage: actual neighboring physical fields, the constructed
common scalar reference, and the source amplitude choice.  All hypotheses
are the literal physical data and explicit scale guards in the data record.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerSmoothLimit EulerPacketRay InnerProductSpace PhysicalGeometryData

structure PhysicalGeometryConclusion {α : Type*} (D : PhysicalGeometryData α)
    (F F₁ Z Z₁ : ℝ → ℝ) : Prop where
  initial_values : F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = D.lam
  F_derivative : ∀ t, HasDerivAt F (F₁ t) t
  Z_derivative : ∀ t, HasDerivAt Z (Z₁ t) t
  F_flux : ∀ t, HasDerivAt (fun s => (1+(D.σ^2*s^2)^2)*F₁ s)
    (2*(1-D.σ^2*(D.σ^2*t^2))*F t) t
  Z_flux : ∀ t, HasDerivAt (fun s => (1+(D.σ^2*s^2)^2)*Z₁ s)
    (2*(1-D.σ^2*(D.σ^2*t^2))*Z t) t
  ray_control : ∀ ξ τ, τ ∈ Icc 0 D.H →
    norm3 (D.ray ξ τ 0-D.σ^2*τ^2) (D.ray ξ τ 1+2*D.σ^2*τ) (D.ray ξ τ 2-1) ≤
      800*D.error*D.Θ^5 ∧ 1/2 ≤ D.ray ξ τ 2 ∧
      ⟪D.r ξ (D.time τ),D.w ξ (D.time τ)⟫_ℝ = 0
  state_error : ∀ ξ τ, τ ∈ Icc 0 D.H →
    |D.velocity ξ τ 1-Z τ|+|D.velocity ξ τ 0+Z₁ τ| ≤ 400000000*D.error*D.Θ^29*(1+D.lam)*F τ
  relative_error : ∀ ξ τ, τ ∈ Icc 1 D.H →
    0 < D.velocity ξ τ 1 ∧ |D.velocity ξ τ 1/Z τ-1| ≤ neighborStabilityConstant*D.error*D.Θ^29 ∧
      |D.velocity ξ τ 0/D.velocity ξ τ 1+Z₁ τ/Z τ| ≤ 10*(neighborStabilityConstant*D.error*D.Θ^29)
  positive_pressure : ∀ ξ τ, τ ∈ Icc 1 D.H →
    0 < ⟪D.r ξ (D.time τ),(D.M ξ (D.time τ)) (D.w ξ (D.time τ))⟫_ℝ
  target_positive : 0 < D.targetSize
  target_growth : D.s₀*exp (1/(4*D.σ)) ≤ 4*D.Θ*D.targetSize
  horizon_size : ∀ ξ τ, τ ∈ Icc 1 D.H → D.size ξ τ ≤ 64*exp 6*D.targetSize
  early_size : ∀ ξ τ, τ ∈ Icc 0 1 →
    D.size ξ τ/D.targetSize ≤ 8232*exp 9*D.Θ^5*exp (-(1/(4*D.σ)))
  next_frame :
    |D.nextCoupling/D.a-1| ≤ D.y^4+D.σ^2*D.y^2+8*D.σ*D.y^3+30000000*neighborStabilityConstant*D.error*D.Θ^40 ∧
    |(D.y⁻¹)^2*D.nextTilt-1| ≤ 1500*D.σ+30000000*neighborStabilityConstant*D.error*D.Θ^40
  compression_bound : D.nextCompression ≤ -(D.targetShear*D.ε)/(10*D.target)+3*(D.G+D.d)
  compression_negative : D.nextCompression < 0
  amplitude_nonneg : 0 ≤ D.amplitude
  amplitude_normalization : D.amplitude*D.targetSize = D.δ*D.hchild
  amplitude_exponential : D.amplitude ≤ (4*D.Θ*D.δ*D.hchild/D.s₀)*exp (-(1/(4*D.σ)))
  amplitude_profile : ∀ τ ∈ Icc 0 D.H, D.amplitude*Z τ ≤ 8*exp 6*D.δ*D.hchild/D.s₀
  amplitude_profile_sup : sSup ((fun τ => D.amplitude*Z τ) '' Icc 0 D.H) ≤ 8*exp 6*D.δ*D.hchild/D.s₀
  physical_profile_continuous :
    ContinuousOn (physicalProfile Z D.t₀ D.a D.ε) (Icc D.t₀ (D.time D.H))
  physical_profile_positive : ∀ t ∈ Icc D.t₀ (D.time D.H), 0 < physicalProfile Z D.t₀ D.a D.ε t
  tangent_propagator : ∀ ξ (u : ℝ → Space),
    (∀ t ∈ D.S, HasDerivWithinAt u
      (-(D.M ξ t) (u t)+(2*⟪D.r ξ t,(D.M ξ t) (u t)⟫_ℝ/‖D.r ξ t‖^2) • D.r ξ t) D.S t) →
    ⟪D.r ξ D.t₀,u D.t₀⟫_ℝ = 0 →
    ∀ s t, s ∈ Icc D.t₀ (D.time D.H) → t ∈ Icc D.t₀ (D.time D.H) → s ≤ t →
      ‖u t‖ ≤ (560*D.Θ^10/D.ε)*
        (physicalProfile Z D.t₀ D.a D.ε t/physicalProfile Z D.t₀ D.a D.ε s)*‖u s‖

theorem PhysicalGeometryData.exists_geometry {α : Type*} (D : PhysicalGeometryData α) :
    ∃ F F₁ Z Z₁ : ℝ → ℝ, PhysicalGeometryConclusion D F F₁ Z Z₁ := by
  have hK : 1 ≤ neighborStabilityConstant :=
    (by norm_num : (1:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge
  obtain ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ, hray, herr, hrel, _⟩ :=
    physical_family_amplification_and_size D.center D.sigma_pos D.sigma_small D.horizon_one D.horizon_le_Theta
      D.a_lower D.epsilon_pos D.Theta_lower D.G_lower D.d_nonneg D.ray_scale_pos D.slope_nonneg D.small
      D.time_maps D.M_continuous D.B_derivative D.old_ray_equation D.old_velocity_equation
      D.ray_equation D.velocity_equation D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent
      D.initial_tangent D.B_bound D.B_derivative_bound D.E_bound D.parent_decomposition
      D.initial_coupling D.initial_tilt D.initial_shear D.initial_ray_error D.initial_velocity_error
  have hZ₁pos : 0 ≤ Z₁ 0 := by rw [hZ₁0]; exact D.slope_nonneg
  have hZpos := EulerPacketGrowth.equation30_global_positive D.sigma_pos D.sigma_small
    (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos
  have hsub : Icc (1:ℝ) D.H ⊆ Icc 0 D.H := fun _ ht => ⟨by linarith only [ht.1], ht.2⟩
  have htarget : D.target ∈ Icc 0 D.H := ⟨D.target_pos.le, D.target_le_horizon⟩
  have htarget1 : D.target ∈ Icc 1 D.H := ⟨D.target_one, D.target_le_horizon⟩
  have hcoords (ξ : α) (τ : ℝ) (hτ : τ ∈ Icc 0 D.H) :
      |D.ray ξ τ 0-D.σ^2*τ^2| ≤ 800*D.error*D.Θ^5 ∧
      |D.ray ξ τ 1-(-2*D.σ^2*τ)| ≤ 800*D.error*D.Θ^5 ∧
      |D.ray ξ τ 2-1| ≤ 800*D.error*D.Θ^5 := by
    have hh : norm3 (D.ray ξ τ 0-D.σ^2*τ^2) (D.ray ξ τ 1+2*D.σ^2*τ) (D.ray ξ τ 2-1) ≤
        800*D.error*D.Θ^5 := (hray ξ τ hτ).1
    rw [show D.ray ξ τ 1-(-2*D.σ^2*τ) = D.ray ξ τ 1+2*D.σ^2*τ by ring]
    dsimp [norm3] at hh
    constructor
    · linarith only [hh, abs_nonneg (D.ray ξ τ 1+2*D.σ^2*τ), abs_nonneg (D.ray ξ τ 2-1)]
    constructor
    · linarith only [hh, abs_nonneg (D.ray ξ τ 0-D.σ^2*τ^2), abs_nonneg (D.ray ξ τ 2-1)]
    · linarith only [hh, abs_nonneg (D.ray ξ τ 0-D.σ^2*τ^2), abs_nonneg (D.ray ξ τ 1+2*D.σ^2*τ)]
  have htcoords := hcoords D.center D.target htarget
  have htstate := hrel D.center D.target htarget1
  have htframes := D.target_time_mem
  have hsizeTarget := physical_ideal_size_comparison_order40 D.m D.v (D.r D.center) (D.w D.center)
    D.ray_scale_pos D.epsilon_pos D.sigma_pos D.sigma_small
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes) (D.old_tangent _ htframes)
    (hray D.center D.target htarget).2.2 D.Theta_lower hK D.error_nonneg D.epsilon_le_error D.small
    D.target_one D.target_le_Theta (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos
    htcoords.1 htcoords.2.1 htcoords.2.2 htstate.2.1 htstate.2.2
  have hgrowth := physical_target_exponential_lower D.m D.v (D.r D.center) (D.w D.center)
    D.ray_scale_pos (ne_of_gt D.epsilon_pos) D.sigma_pos D.sigma_small D.target_from_sigma D.target_le_Theta
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes) (D.old_tangent _ htframes)
    (hray D.center D.target htarget).2.1 (htstate.2.1.trans D.relative_error_small)
    (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos
  have hsize := physical_horizon_size_bound D.center (fun _ => D.m) (fun _ => D.v) D.r D.w
    D.ray_scale_pos D.epsilon_pos D.sigma_pos D.sigma_small D.target_one D.target_le_horizon D.horizon_le_Theta
    D.short_extension D.Theta_lower hK D.error_nonneg D.epsilon_le_error D.small
    (fun _ τ hτ => D.old_ray_nonzero _ (D.time_mem (hsub hτ)))
    (fun _ τ hτ => D.old_velocity_nonzero _ (D.time_mem (hsub hτ)))
    (fun _ τ hτ => D.old_tangent _ (D.time_mem (hsub hτ)))
    (fun ξ τ hτ => (hray ξ τ (hsub hτ)).2.2)
    (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos
    (fun ξ τ hτ => (hcoords ξ τ (hsub hτ)).1)
    (fun ξ τ hτ => (hcoords ξ τ (hsub hτ)).2.1)
    (fun ξ τ hτ => (hcoords ξ τ (hsub hτ)).2.2)
    (fun ξ τ hτ => (hrel ξ τ hτ).2.1) (fun ξ τ hτ => (hrel ξ τ hτ).2.2)
  have htoH : Icc (0:ℝ) D.target ⊆ Icc 0 D.H := fun _ ht => ⟨ht.1, ht.2.trans D.target_le_horizon⟩
  have hearly := early_physical_size_suppression D.center D.m D.v D.r D.w
    D.ray_scale_pos D.epsilon_pos D.epsilon_le_one D.sigma_pos D.sigma_small D.Theta_lower D.target_le_Theta
    D.target_from_sigma D.slope_nonneg (show 0 ≤ 400000000*D.error*D.Θ^29 by positivity [D.error_nonneg, D.Theta_pos])
    D.scalar_error_small (show 0 ≤ 800*D.error*D.Θ^5 by positivity [D.error_nonneg, D.Theta_pos]) D.ray_error_small
    (fun τ hτ => D.old_ray_nonzero _ (D.time_mem (htoH hτ)))
    (fun τ hτ => D.old_velocity_nonzero _ (D.time_mem (htoH hτ)))
    (fun τ hτ => D.old_tangent _ (D.time_mem (htoH hτ)))
    (fun ξ τ hτ => (hray ξ τ (htoH hτ)).2.2)
    (fun ξ τ hτ => (hcoords ξ τ (htoH hτ)).1)
    (fun ξ τ hτ => (hcoords ξ τ (htoH hτ)).2.1)
    (fun ξ τ hτ => (hcoords ξ τ (htoH hτ)).2.2)
    hF hZ hfluxF hfluxZ hF0 hF₁0 hZ0 hZ₁0 (fun ξ τ hτ => herr ξ τ (htoH hτ))
  have hPeq : D.σ^2*D.target^2 = (D.y⁻¹)^2 := by
    dsimp [target]
    field_simp [ne_of_gt D.sigma_pos]
  have hQeq : 2*D.σ^2*D.target = 2*D.σ*D.y⁻¹ := by
    dsimp [target]
    field_simp [ne_of_gt D.sigma_pos]
  have hframeP : |D.ray D.center D.target 0-(D.y⁻¹)^2| ≤ 800*D.error*D.Θ^5 := by
    simpa only [hPeq] using htcoords.1
  have hframeQ : |D.ray D.center D.target 1+2*D.σ*D.y⁻¹| ≤ 800*D.error*D.Θ^5 := by
    simpa only [neg_mul, sub_neg_eq_add, hQeq] using htcoords.2.1
  have hframe := physical_frame_renewal_order40 (D.M D.center D.targetTime) D.m D.v (D.r D.center) (D.w D.center)
    (ne_of_gt D.a_pos) D.ray_scale_pos D.epsilon_pos
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes) (D.old_tangent _ htframes)
    (hray D.center D.target htarget).2.2 htstate.1 D.sigma_pos D.sigma_small D.y_pos D.y_small
    D.Theta_lower hK D.error_nonneg D.epsilon_le_error D.target_le_Theta D.small
    (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos hframeP hframeQ htcoords.2.2 htstate.2.2
    (D.action_error D.center htarget)
  have hcompressQ : |D.ray D.center D.target 1+2*D.σ^2*D.target| ≤ 800*D.error*D.Θ^5 := by
    simpa only [neg_mul, sub_neg_eq_add] using htcoords.2.1
  have hcomp := physical_target_compression (D.B D.targetTime) (D.M D.center D.targetTime)
    (D.E D.center D.targetTime) D.targetShear D.m D.v (D.r D.center)
    (ne_of_gt D.ray_scale_pos) D.epsilon_pos
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes) (D.old_tangent _ htframes)
    (D.parent_decomposition D.center _ htframes) (sq_pos_of_pos D.sigma_pos)
    (by nlinarith only [D.sigma_pos, D.sigma_small] : D.σ^2 ≤ 1) D.target_pos D.target_le_Theta
    D.Theta_lower hK D.error_nonneg D.epsilon_le_error D.target_shear_pos.le D.small D.target_scale
    htcoords.1 hcompressQ htcoords.2.2
  have hampProfile := primaryAmplitude_profile_bound (D.r D.center) (D.w D.center)
    (targetTime := D.targetTime) D.delta_nonneg D.child_nonneg D.ray_scale_pos D.sigma_pos D.sigma_small
    D.target_one D.short_extension (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos hsizeTarget.1
  have hzcont : ContinuousOn Z (Icc 0 D.H) := fun t ht => (hZ t).continuousAt.continuousWithinAt
  refine ⟨F, F₁, Z, Z₁, {
    initial_values := ⟨hF0, hF₁0, hZ0, hZ₁0⟩
    F_derivative := hF
    Z_derivative := hZ
    F_flux := hfluxF
    Z_flux := hfluxZ
    ray_control := hray
    state_error := herr
    relative_error := hrel
    positive_pressure := ?_
    target_positive := hgrowth.1
    target_growth := hgrowth.2
    horizon_size := hsize
    early_size := hearly.2
    next_frame := hframe
    compression_bound := ?_
    compression_negative := hcomp.2 D.compression_domination
    amplitude_nonneg := primaryAmplitude_nonneg _ _ _ _ _ D.delta_nonneg D.child_nonneg
    amplitude_normalization := primaryAmplitude_target_identity _ _ _ _ _ hgrowth.1
    amplitude_exponential := primaryAmplitude_exponential_bound _ _ D.delta_nonneg D.child_nonneg D.ray_scale_pos D.Theta_pos hgrowth.2
    amplitude_profile := hampProfile
    amplitude_profile_sup := ?_
    physical_profile_continuous := physicalProfile_continuousOn D.a_pos D.epsilon_pos hzcont
    physical_profile_positive := physicalProfile_positive D.a_pos D.epsilon_pos (fun t ht => hZpos t ht.1)
    tangent_propagator := ?_ }⟩
  · intro ξ τ hτ
    have hp := hcoords ξ τ (hsub hτ)
    have hv := hrel ξ τ hτ
    exact (physical_pressure_positive_order40 (D.M ξ (D.time τ)) D.m D.v (D.r ξ) (D.w ξ)
      D.a_pos D.ray_scale_pos D.epsilon_pos
      (D.old_ray_nonzero _ (D.time_mem (hsub hτ))) (D.old_velocity_nonzero _ (D.time_mem (hsub hτ)))
      (D.old_tangent _ (D.time_mem (hsub hτ))) (hray ξ τ (hsub hτ)).2.2 hv.1
      D.sigma_pos D.sigma_small D.Theta_lower hK D.error_nonneg D.sigma_Theta hτ.1
      (hτ.2.trans D.horizon_le_Theta) D.small (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos
      hp.1 hp.2.1 hp.2.2 hv.2.2 (D.action_error ξ (hsub hτ))).2
  · have hn := add_le_add (D.B_bound _ htframes) (D.E_bound D.center _ htframes)
    exact hcomp.1.trans (by nlinarith only [hn])
  · apply csSup_le
    · exact ⟨D.amplitude*Z 0, 0, ⟨le_rfl, D.horizon_pos.le⟩, rfl⟩
    · rintro _ ⟨τ, hτ, rfl⟩
      exact hampProfile τ hτ
  · intro ξ u hu hutangent
    have hp := physical_tangent_propagator D.sigma_pos D.sigma_small D.horizon_pos D.horizon_le_Theta
      D.a_lower D.epsilon_pos D.Theta_lower D.G_lower D.d_nonneg (ne_of_gt D.ray_scale_pos)
      D.propagator_small D.time_maps (D.M_continuous ξ) D.B_derivative D.old_ray_equation D.old_velocity_equation
      (D.ray_equation ξ) hu D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent hutangent
      D.B_bound D.B_derivative_bound (D.E_bound ξ) (D.parent_decomposition ξ) D.initial_coupling D.initial_tilt
      D.initial_shear (D.initial_ray_error ξ) (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 hZ₁pos
    exact physical_propagation_of_scaled u Z D.a_pos D.epsilon_pos hp.2.2

end EulerPacketMovingFrame

end
