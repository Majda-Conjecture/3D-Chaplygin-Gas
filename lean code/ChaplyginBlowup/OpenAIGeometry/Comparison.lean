import ChaplyginBlowup.OpenAIGeometry.RescaledSystem
import Mathlib.LinearAlgebra.CrossProduct
import ChaplyginBlowup.OpenAIGeometry.Foundation

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketNeighborStability.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Relative stability with an actual initial velocity discrepancy.  This keeps
the neighbor-data contribution in the Duhamel estimate rather than requiring
the perturbed velocity to have exactly the center initial data.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketBridge EulerPacketPerturbation EulerPacketGrowth
  EulerClosedIntervalDerivativeExtension

theorem velocity_difference_bound
    {σ Θ T e : ℝ} {F F₁ G G₁ Z Z₁ U U₁ V V₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 ≤ T) (hT : T ≤ Θ) (he : 0 ≤ e) (hsmall : 40*e*Θ^21 ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hG : ∀ t, 0 ≤ t → HasDerivAt G (G₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
      (2*(1-σ^2*(σ^2*t^2))*F t) t)
    (hfluxG : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*G₁ s)
      (2*(1-σ^2*(σ^2*t^2))*G t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U (U₁ t) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (V₁ t) t)
    (hU₁c : ContinuousOn U₁ (Icc 0 T)) (hV₁c : ContinuousOn V₁ (Icc 0 T))
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (herror : ∀ t ∈ Icc 0 T,
      |U₁ t-idealVelocityFirst (σ^2) t (U t) (V t)|+|V₁ t+U t| ≤
        (e*Θ^12)*(|U t|+|V t|)) :
    ∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤
      20*Θ^8*F t*(|V 0-Z 0|+|U 0+Z₁ 0|)+800*e*Θ^29*F t*(|V 0|+|U 0|) := by
  let f : ℝ → ℝ := fun t => V₁ t+U t
  let g : ℝ → ℝ := fun t => -U₁ t+idealVelocityFirst (σ^2) t (U t) (V t)
  have hUc : ContinuousOn U (Icc 0 T) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hVc : ContinuousOn V (Icc 0 T) := fun t ht => (hV t ht).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc 0 T) := hV₁c.add hUc
  have hgc : ContinuousOn g (Icc 0 T) := hU₁c.neg.add (continuousOn_idealVelocityFirst hUc hVc)
  have hY : ∀ t ∈ Icc 0 T, HasDerivAt V (-U t+f t) t := by
    intro t ht
    exact (velocity_scalar_flux (β := σ^2) (hU t ht) (hV t ht)).1
  have hfluxY : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*(-U s))
      (2*(1-σ^2*(σ^2*t^2))*V t+(1+(σ^2*t^2)^2)*g t) t := by
    intro t ht
    exact (velocity_scalar_flux (β := σ^2) (hU t ht) (hV t ht)).2
  have hforcing : ∀ t ∈ Icc 0 T, |f t|+|g t| ≤ (e*Θ^12)*(|V t|+|-U t|) := by
    intro t ht
    have hg : |g t| = |U₁ t-idealVelocityFirst (σ^2) t (U t) (V t)| := by
      dsimp [g]
      rw [neg_add_eq_sub, abs_sub_comm]
    rw [hg, abs_neg]
    dsimp [f]
    linarith only [herror t ht]
  have hδ : 0 ≤ e*Θ^12 := by positivity
  have hs : 20*Θ^8*(e*Θ^12)*(T-0) ≤ 1/2 := by
    have hm := mul_le_mul_of_nonneg_left hT (show 0 ≤ 20*e*Θ^20 by positivity)
    nlinarith only [hsmall, hm]
  have hh := equation30_perturbed_difference_bound hσ hσsmall hΘ (by norm_num : (0:ℝ) ≤ 0)
    hT0 hT hδ hs hF hG hfluxF hfluxG hF0 hF₁0 hG₁0 hY hfluxY hZ hfluxZ hfc hgc hforcing
  have habs (x y : ℝ) : |-x-y| = |x+y| := by rw [show -x-y = -(x+y) by ring, abs_neg]
  intro t ht
  have h := hh t ht
  simp only [hF0, div_one, habs, abs_neg] at h
  convert! h using 1
  ring

theorem velocity_difference_bound_within
    {σ Θ T e : ℝ} {F F₁ G G₁ Z Z₁ U U₁ V V₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hsmall : 40*e*Θ^21 ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hG : ∀ t, 0 ≤ t → HasDerivAt G (G₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
      (2*(1-σ^2*(σ^2*t^2))*F t) t)
    (hfluxG : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*G₁ s)
      (2*(1-σ^2*(σ^2*t^2))*G t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U (U₁ t) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V (V₁ t) (Icc 0 T) t)
    (hU₁c : ContinuousOn U₁ (Icc 0 T)) (hV₁c : ContinuousOn V₁ (Icc 0 T))
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (herror : ∀ t ∈ Icc 0 T,
      |U₁ t-idealVelocityFirst (σ^2) t (U t) (V t)|+|V₁ t+U t| ≤
        (e*Θ^12)*(|U t|+|V t|)) :
    ∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤
      20*Θ^8*F t*(|V 0-Z 0|+|U 0+Z₁ 0|)+800*e*Θ^29*F t*(|V 0|+|U 0|) := by
  obtain ⟨U', hUeq, hU'⟩ := exists_extension hT0 hU
  obtain ⟨V', hVeq, hV'⟩ := exists_extension hT0 hV
  have he' : ∀ t ∈ Icc 0 T,
      |U₁ t-idealVelocityFirst (σ^2) t (U' t) (V' t)|+|V₁ t+U' t| ≤
        (e*Θ^12)*(|U' t|+|V' t|) := by
    intro t ht
    simpa only [hUeq ht, hVeq ht] using herror t ht
  have hh := velocity_difference_bound hσ hσsmall hΘ hT0.le hT he hsmall hF hG hfluxF hfluxG
    hF0 hF₁0 hG₁0 hU' hV' hU₁c hV₁c hZ hfluxZ he'
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  intro t ht
  simpa only [hUeq ht, hVeq ht, hUeq h0, hVeq h0] using hh t ht

/-- Converting the retained initial discrepancy to the source's neighbor
normalization costs no additional power of `Θ`. -/
theorem neighbor_initial_error_bound
    {Θ e η lam Ft u₀ v₀ L : ℝ}
    (hΘ : 1 ≤ Θ) (he : 0 ≤ e) (hlam : 0 ≤ lam) (hFt : 0 ≤ Ft)
    (hi : |v₀-1|+|u₀+lam| ≤ η)
    (hb : L ≤ 20*Θ^8*Ft*(|v₀-1|+|u₀+lam|)+800*e*Θ^29*Ft*(|v₀|+|u₀|)) :
    L ≤ (20*η*Θ^8+800*e*Θ^29*(1+lam+η))*Ft := by
  have hv := abs_add_le (v₀-1) 1
  have hu := abs_add_le (u₀+lam) (-lam)
  simp only [sub_add_cancel, abs_one, add_neg_cancel_right, abs_neg, abs_of_nonneg hlam] at hv hu
  have hnorm : |v₀|+|u₀| ≤ 1+lam+η := by linarith only [hv, hu, hi]
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 20*Θ^8*Ft by positivity)
  have h2 := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 800*e*Θ^29*Ft by positivity)
  nlinarith only [hb, h1, h2]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketNeighborControlled.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The normalized physical equations retain the actual neighboring initial
discrepancy.  The scalar comparison solutions below are constructed, and
the third ray coordinate and all denominator bounds follow from the ray
equation.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set Real EulerPacketRay EulerPacketBridge EulerPacketGrowth
  EulerPacketPerturbation EulerPacketFrameStability EulerPacketExistence

theorem ray_controlled_velocity_error_within
    {β Θ T e ε : ℝ} {R A C : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 < T) (hT : T ≤ Θ)
    (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e) (hsmall : 10000*e*Θ^5 ≤ 1)
    (hRc : ∀ i j, ContinuousOn (fun t => R t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (R t 0 0*P t+R t 0 1*Q t+R t 0 2*N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (R t 1 0*P t+R t 1 1*Q t+R t 1 2*N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (R t 2 0*P t+R t 2 1*Q t+R t 2 2*N t) (Icc 0 T) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j-idealRayEntry β i j| ≤ 4*e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j-idealVelocityEntry β i j| ≤ 3*e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ j,
      |C t 0 j-idealUnprojectedEntry 0 j| ≤ 5*e ∧
      |C t 1 j-idealUnprojectedEntry 1 j| ≤ 5*e)
    (hinitial : norm3 (P 0) (Q 0) (N 0-1) ≤ e) :
    ∀ t ∈ Icc 0 T,
      (norm3 (P t-β*t^2) (Q t+2*β*t) (N t-1) ≤ 800*e*Θ^5 ∧ 1/2 ≤ N t) ∧
      ∀ U V : ℝ,
        |velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) U V-idealVelocityFirst β t U V|+
          |velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) U V+U| ≤
            200000*e*Θ^12*(|U|+|V|) := by
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hs : 400*(4*e)*Θ^5 ≤ 1 := by nlinarith only [hsmall, mul_nonneg he (pow_nonneg hΘ0 5)]
  have hi : norm3 (P 0) (Q 0) (N 0-1) ≤ 4*e := hinitial.trans (by linarith only [he])
  have hnear := ray_closeness_within hβ hβupper hΘ hT0 hT
    (show 0 ≤ 4*e by positivity) hs hRc hP hQ hN hRclose hi
  intro t ht
  obtain ⟨herr, hn⟩ := hnear t ht
  have herr' : norm3 (P t-β*t^2) (Q t+2*β*t) (N t-1) ≤ 800*e*Θ^5 := by
    nlinarith only [herr]
  refine ⟨⟨herr', hn⟩, ?_⟩
  intro U V
  have herrorP : |P t-β*t^2| ≤ 800*e*Θ^5 := by
    unfold norm3 at herr'
    linarith only [herr', abs_nonneg (Q t+2*β*t), abs_nonneg (N t-1)]
  have herrorQ : |Q t-(-2*β*t)| ≤ 800*e*Θ^5 := by
    have heq : Q t-(-2*β*t) = Q t+2*β*t := by ring
    rw [heq]
    unfold norm3 at herr'
    linarith only [herr', abs_nonneg (P t-β*t^2), abs_nonneg (N t-1)]
  have herrorN : |N t-1| ≤ 800*e*Θ^5 := by
    unfold norm3 at herr'
    linarith only [herr', abs_nonneg (P t-β*t^2), abs_nonneg (Q t+2*β*t)]
  have htΘ : t ≤ Θ := ht.2.trans hT
  have ht2 : t^2 ≤ Θ^2 := (sq_le_sq₀ ht.1 hΘ0).mpr htΘ
  have hP₀ : |β*t^2| ≤ Θ^2 := by
    rw [abs_of_nonneg (mul_nonneg hβ (sq_nonneg t))]
    nlinarith only [mul_le_mul_of_nonneg_right hβupper (sq_nonneg t), ht2]
  have hQ₀ : |-2*β*t| ≤ 2*Θ^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg ht.1]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith only [mul_le_mul_of_nonneg_right hβupper ht.1, htΘ, hΘ, sq_nonneg (Θ-1)]
  have hb : |β| ≤ 1 := by rwa [abs_of_nonneg hβ]
  exact velocity_rhs_error_firstTwo hΘ he hε hεe hsmall hb (hAclose t ht)
    (hCclose t ht) hP₀ hQ₀ herrorP herrorQ herrorN

theorem controlled_neighbor_relative_error_within
    {σ Θ T e ε lam : ℝ} {F F₁ G G₁ Z Z₁ U V P Q N : ℝ → ℝ}
    {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hlam : 0 ≤ lam) (hsmall : 8000000*e*Θ^21 ≤ 1)
    (hF : ∀ t, 0 ≤ t → HasDerivAt F (F₁ t) t)
    (hG : ∀ t, 0 ≤ t → HasDerivAt G (G₁ t) t)
    (hfluxF : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
      (2*(1-σ^2*(σ^2*t^2))*F t) t)
    (hfluxG : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*G₁ s)
      (2*(1-σ^2*(σ^2*t^2))*G t) t)
    (hF0 : F 0 = 1) (hF₁0 : F₁ 0 = 0) (hG₁0 : G₁ 0 = 1)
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
    (hZ : ∀ t ∈ Icc 0 T, HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hrayInitial : norm3 (P 0) (Q 0) (N 0-1) ≤ e)
    (hvelocityInitial : |V 0-1|+|U 0+lam| ≤ e)
    (hZ0 : Z 0 = 1) (hZ₁0 : Z₁ 0 = lam) :
    ∀ t ∈ Icc 0 T,
      |V t-Z t|+|U t+Z₁ t| ≤ 400000000*e*Θ^29*(1+lam)*F t := by
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hgeom : 10000*e*Θ^5 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 21)) he
    nlinarith only [hsmall, hh, mul_nonneg he (pow_nonneg hΘ0 21)]
  have he1 : e ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^21) he
    nlinarith only [hsmall, hh, he]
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
  have herror := velocity_difference_bound_within hσ hσsmall hΘ hT0 hT
    (show 0 ≤ 200000*e by positivity) hs hF hG hfluxF hfluxG hF0 hF₁0 hG₁0
    hU hV hU₁c hV₁c hZ hfluxZ (fun t ht => (hcontrol t ht).2 (U t) (V t))
  have hcoef : 20*e*Θ^8+800*(200000*e)*Θ^29*(1+lam+e) ≤ 400000000*e*Θ^29*(1+lam) := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 8 ≤ 29))
      (show 0 ≤ 20*e by positivity)
    have h2 := mul_le_mul_of_nonneg_left (show 1+lam+e ≤ 2*(1+lam) by linarith only [he1, hlam])
      (show 0 ≤ 160000000*e*Θ^29 by positivity)
    nlinarith only [h1, h2, mul_nonneg (mul_nonneg he (pow_nonneg hΘ0 29)) hlam,
      mul_nonneg he (pow_nonneg hΘ0 29)]
  intro t ht
  have hFp : 0 ≤ F t := (equation30_global_positive hσ hσsmall hF hfluxF hF0
    (by rw [hF₁0]) t ht.1).le
  have hh := herror t ht
  rw [hZ0, hZ₁0] at hh
  have hb := neighbor_initial_error_bound hΘ (show 0 ≤ 200000*e by positivity) hlam hFp hvelocityInitial hh
  exact hb.trans (mul_le_mul_of_nonneg_right hcoef hFp)

def neighborStabilityConstant : ℝ := 1000000000*exp 6

theorem neighborStabilityConstant_ge : 1000000000 ≤ neighborStabilityConstant := by
  have h : 1 ≤ exp (6:ℝ) := one_le_exp_iff.mpr (by norm_num)
  unfold neighborStabilityConstant
  linarith only [h]

theorem controlled_neighbor_stage_references_within
    {σ Θ T e ε lam : ℝ} {U V P Q N : ℝ → ℝ} {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hlam : 0 ≤ lam) (hsmall : 1000000*neighborStabilityConstant*e*Θ^40 ≤ 1)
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
    (hvelocityInitial : |V 0-1|+|U 0+lam| ≤ e) :
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
        (2*(1-σ^2*(σ^2*t^2))*F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
        (2*(1-σ^2*(σ^2*t^2))*Z t) t) ∧
      (∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤ 400000000*e*Θ^29*(1+lam)*F t) ∧
      (∀ t ∈ Icc 1 T, 0 < V t ∧ |V t/Z t-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |U t/V t+Z₁ t/Z t| ≤ 10*(neighborStabilityConstant*e*Θ^29)) := by
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  obtain ⟨F, F₁, G, G₁, hF0, hF₁0, _, hG₁0, hF, hG, hfluxF, hfluxG⟩ :=
    equation30_exists_fundamental_system (sq_nonneg σ) hσ2
  obtain ⟨Z, Z₁, hZ0, hZ₁0, hZ, hfluxZ⟩ := equation30_exists_global (sq_nonneg σ) hσ2 1 lam
  have hK := neighborStabilityConstant_ge
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hsmallODE : 8000000*e*Θ^21 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 21 ≤ 40)) he
    have hprod := mul_nonneg (show 0 ≤ neighborStabilityConstant-8 by linarith only [hK])
      (mul_nonneg he (pow_nonneg hΘ0 40))
    nlinarith only [hsmall, hm, hprod]
  have herror := controlled_neighbor_relative_error_within hσ hσsmall hΘ hT0 hT he hε hεe
    hlam hsmallODE (fun t _ => hF t) (fun t _ => hG t) (fun t _ => hfluxF t) (fun t _ => hfluxG t)
    hF0 hF₁0 hG₁0 hRc hAc hCc hP hQ hN hU hV hRclose hAclose hCclose
    (fun t _ => hZ t) (fun t _ => hfluxZ t) hrayInitial hvelocityInitial hZ0 hZ₁0
  refine ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ, herror, ?_⟩
  intro t ht
  let δ := 400000000*e*Θ^29
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hs : 4*exp 6*δ ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 29 ≤ 40))
      (show 0 ≤ neighborStabilityConstant*e by positivity [neighborStabilityConstant])
    have hn : 0 ≤ neighborStabilityConstant*e*Θ^40 := by positivity [neighborStabilityConstant]
    dsimp [δ]
    unfold neighborStabilityConstant at hm hn hsmall
    nlinarith only [hm, hn, hsmall]
  have herror' : |V t-Z t|+|U t+Z₁ t| ≤ δ*(1+lam)*F t :=
    herror t ⟨by linarith only [ht.1], ht.2⟩
  have hc := equation30_relative_state_consequences hσ hσsmall hlam ht.1 hδ hs
    (fun t _ => hF t) (fun t _ => hZ t) (fun t _ => hfluxF t) (fun t _ => hfluxZ t)
    hF0 hF₁0 hZ0 hZ₁0 herror'
  refine ⟨hc.1, ?_, ?_⟩
  · dsimp [δ] at hc
    unfold neighborStabilityConstant
    nlinarith only [hc.2.1, mul_nonneg (mul_nonneg (exp_pos (6:ℝ)).le he) (pow_nonneg hΘ0 29)]
  · dsimp [δ] at hc
    unfold neighborStabilityConstant
    nlinarith only [hc.2.2, mul_nonneg (mul_nonneg (exp_pos (6:ℝ)).le he) (pow_nonneg hΘ0 29)]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalNeighbor.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Actual neighboring physical primaries satisfy the amplification estimate
with their genuine initial discrepancy.  The source moving frame is the
center frame.  Its neighboring matrix perturbation is part of the actual
parent error; all scaled coefficient and ray bounds are derived here.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketStage EulerPacketPerturbation InnerProductSpace ContinuousLinearMap

theorem physical_neighbor_stage_references
    {B B₁ M E : ℝ → Space →L[ℝ] Space} {m v r w : ℝ → Space}
    {c s₀ t₀ a ε σ Θ T G d lam : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0) (hlam : 0 ≤ lam)
    (hsmall : 1000000*neighborStabilityConstant*(16*(ε*Θ*(4*G)^2+d))*Θ^40 ≤ 1)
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
    (hvelocityInitial : |scaledVelocity m v w t₀ a ε 0 1-1|+
      |scaledVelocity m v w t₀ a ε 0 0+lam| ≤ 16*(ε*Θ*(4*G)^2+d)) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    let U := fun τ => scaledVelocity m v w t₀ a ε τ 0
    let V := fun τ => scaledVelocity m v w t₀ a ε τ 1
    (∀ τ ∈ Icc 0 T,
      norm3 (scaledRay m v r s₀ t₀ a ε τ 0-σ^2*τ^2)
        (scaledRay m v r s₀ t₀ a ε τ 1+2*σ^2*τ)
        (scaledRay m v r s₀ t₀ a ε τ 2-1) ≤ 800*e*Θ^5 ∧
      1/2 ≤ scaledRay m v r s₀ t₀ a ε τ 2 ∧
      ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0) ∧
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
        (2*(1-σ^2*(σ^2*t^2))*F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
        (2*(1-σ^2*(σ^2*t^2))*Z t) t) ∧
      (∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤ 400000000*e*Θ^29*(1+lam)*F t) ∧
      (∀ t ∈ Icc 1 T, 0 < V t ∧ |V t/Z t-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |U t/V t+Z₁ t/Z t| ≤ 10*(neighborStabilityConstant*e*Θ^29)) := by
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
  have hK : 1 ≤ neighborStabilityConstant := le_trans (by norm_num) neighborStabilityConstant_ge
  have hbase : 1000000*e*Θ^40 ≤ 1 := by
    have hnonneg := mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg he (pow_nonneg hΘ0 40))
    change 1000000*neighborStabilityConstant*e*Θ^40 ≤ 1 at hsmall
    nlinarith only [hsmall, hnonneg]
  have heΘ : e ≤ e*Θ^40 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hΘ : 1 ≤ Θ^40) he
  have heSmall : e ≤ 1 := by nlinarith only [hbase, heΘ, he]
  have hpow : e*Θ^5 ≤ e*Θ^40 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 5 ≤ 40)) he
  have hsmallRay : 400*(4*e)*Θ^5 ≤ 1 := by
    nlinarith only [hbase, hpow, mul_nonneg he (pow_nonneg hΘ0 5)]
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
  refine ⟨?_, ?_⟩
  · intro τ hτ
    refine ⟨?_, (hnear τ hτ).2, hpair τ hτ⟩
    nlinarith only [(hnear τ hτ).1]
  · exact controlled_neighbor_stage_references_within hσ hσsmall hΘ hT0 hT he hε.le herr.1 hlam hsmall
      hRmc hAmc hCmc hP hQ hN (fun τ hτ => (hUV τ hτ).1) (fun τ hτ => (hUV τ hτ).2)
      hRclose (fun τ hτ => (herr.2 τ (hsub hτ)).2.1) (fun τ hτ => (herr.2 τ (hsub hτ)).2.2)
      hrInitial hvelocityInitial

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalSize.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Actual physical norms and normalized next-frame coupling in the scaled
coordinates of source (28).  These are identities for the constructed
coordinate maps, rather than assumptions on a model system.
-/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketCrossProduct InnerProductSpace ContinuousLinearMap

def velocityDenominator (ε r w₃ : ℝ) : ℝ := 1+ε^2*(r^2+w₃^2)

theorem velocityDenominator_pos (ε r w₃ : ℝ) : 0 < velocityDenominator ε r w₃ := by
  unfold velocityDenominator
  positivity

def normalizedCoupling (M : Space →L[ℝ] Space) (r w : Space) : ℝ :=
  ⟪unit r,M (unit w)⟫_ℝ

def normalizedTilt (M : Space →L[ℝ] Space) (r w : Space) : ℝ :=
  ⟪cross (unit r) (unit w),M (unit w)⟫_ℝ/normalizedCoupling M r w

theorem normalizedCoupling_eq (M : Space →L[ℝ] Space) (r w : Space) :
    normalizedCoupling M r w = ⟪r,M w⟫_ℝ/(‖r‖*‖w‖) := by
  simp only [normalizedCoupling, unit, map_smul, real_inner_smul_left,
    real_inner_smul_right, div_eq_mul_inv, mul_inv_rev]
  ring

theorem cross_smul_smul (a b : ℝ) (r w : Space) :
    cross (a • r) (b • w) = (a*b) • cross r w := by
  change crossBilinear (a • r) (b • w) = (a*b) • crossBilinear r w
  simp only [map_smul, smul_apply, smul_smul]
  rw [mul_comm b a]

theorem normalizedTilt_eq (M : Space →L[ℝ] Space) (r w : Space)
    (hr : r ≠ 0) (hw : w ≠ 0) (hflux : ⟪r,M w⟫_ℝ ≠ 0) :
    normalizedTilt M r w = ⟪cross r w,M w⟫_ℝ/(‖w‖*⟪r,M w⟫_ℝ) := by
  rw [normalizedTilt, normalizedCoupling_eq]
  simp only [unit, cross_smul_smul, map_smul, real_inner_smul_left, real_inner_smul_right]
  have hrn := norm_ne_zero_iff.mpr hr
  have hwn := norm_ne_zero_iff.mpr hw
  field_simp

theorem scaledRay_norm_sq (m v r : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖r (physicalTime t₀ a ε τ)‖^2 = s₀^2*
      rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
        (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2) := by
  rw [← movingDenominator_eq m v r _ hm hv hmv]
  exact movingDenominator_scaling m v r hs₀ hε

theorem scaledRay_norm (m v r : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖r (physicalTime t₀ a ε τ)‖ = |s₀| *
      Real.sqrt (rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
        (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2)) := by
  calc
    _ = Real.sqrt (‖r (physicalTime t₀ a ε τ)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [scaledRay_norm_sq m v r hs₀ hε hm hv hmv,
      Real.sqrt_mul (sq_nonneg s₀), Real.sqrt_sq_eq_abs]

theorem scaledVelocity_norm_sq (m v w : ℝ → Space) {t₀ a ε τ : ℝ}
    (hε : ε ≠ 0) (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    ‖w (physicalTime t₀ a ε τ)‖^2 = ε^2*(scaledVelocity m v w t₀ a ε τ 0)^2+
      (scaledVelocity m v w t₀ a ε τ 1)^2+ε^2*(scaledVelocity m v w t₀ a ε τ 2)^2 := by
  have h := frame_norm_sq (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))
    (w (physicalTime t₀ a ε τ)) (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)
  change (∑ j : Fin 3, (movingVelocity m v w (physicalTime t₀ a ε τ) j)^2) = _ at h
  simp_rw [← scaledVelocity_restore m v w hε] at h
  norm_num [Fin.sum_univ_three, velocityScale, Fin.ext_iff] at h
  nlinarith only [h]

theorem scaledVelocity_norm_ratio_sq (m v w : ℝ → Space) {t₀ a ε τ : ℝ}
    (hε : ε ≠ 0) (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    ‖w (physicalTime t₀ a ε τ)‖^2 = (scaledVelocity m v w t₀ a ε τ 1)^2*
      velocityDenominator ε (scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1)
        (scaledVelocity m v w t₀ a ε τ 2/scaledVelocity m v w t₀ a ε τ 1) := by
  rw [scaledVelocity_norm_sq m v w hε hm hv hmv]
  unfold velocityDenominator
  field_simp
  ring

theorem scaledVelocity_norm_ratio (m v w : ℝ → Space) {t₀ a ε τ : ℝ}
    (hε : ε ≠ 0) (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    ‖w (physicalTime t₀ a ε τ)‖ = |scaledVelocity m v w t₀ a ε τ 1| *
      Real.sqrt (velocityDenominator ε
        (scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1)
        (scaledVelocity m v w t₀ a ε τ 2/scaledVelocity m v w t₀ a ε τ 1)) := by
  calc
    _ = Real.sqrt (‖w (physicalTime t₀ a ε τ)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = _ := by rw [scaledVelocity_norm_ratio_sq m v w hε hm hv hmv hV,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The exact physical size used in source (36), expressed through actual
ray and velocity coordinates. -/
theorem physical_primary_size (m v r w : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : 0 < s₀) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε τ 1) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ =
      s₀*Real.sqrt (rayDenominator ε (R 0) (R 1) (R 2))*V 1*
        Real.sqrt (velocityDenominator ε (V 0/V 1) (V 2/V 1)) := by
  rw [scaledRay_norm m v r (ne_of_gt hs₀) hε hm hv hmv,
    scaledVelocity_norm_ratio m v w hε hm hv hmv (ne_of_gt hV), abs_of_pos hs₀, abs_of_pos hV]
  dsimp
  ring

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketOrientedCoordinates.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Oriented cross products in the actual normalized primary frame. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketCrossProduct InnerProductSpace ContinuousLinearMap WithLp

def frameCoordinates (p q x : Space) (i : Fin 3) : ℝ := ⟪frame p q i,x⟫_ℝ

def frameVector (p q : Space) (X : Fin 3 → ℝ) : Space :=
  X 0 • p+X 1 • q+X 2 • cross p q

theorem frameVector_coordinates (p q x : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    frameVector p q (frameCoordinates p q x) = x := by
  have h := (frameBasis p q hp hq hpq).sum_repr' x
  simp only [frameBasis_apply, Fin.sum_univ_three] at h
  dsimp [frame] at h
  exact h

theorem cross_add_left (x y z : Space) : cross (x+y) z = cross x z+cross y z := by
  change crossBilinear (x+y) z = crossBilinear x z+crossBilinear y z
  simp only [map_add, add_apply]

theorem cross_add_right (x y z : Space) : cross x (y+z) = cross x y+cross x z := by
  exact (crossBilinear x).map_add y z

theorem cross_smul_left (a : ℝ) (x y : Space) : cross (a • x) y = a • cross x y := by
  change crossBilinear (a • x) y = a • crossBilinear x y
  simp only [map_smul, smul_apply]

theorem cross_smul_right (a : ℝ) (x y : Space) : cross x (a • y) = a • cross x y := by
  exact (crossBilinear x).map_smul a y

theorem cross_same (x : Space) : cross x x = 0 := by
  simp only [cross, _root_.cross_self, toLp_zero]

theorem cross_swap (x y : Space) : cross y x = -cross x y := by
  simp only [cross, ← _root_.cross_anticomm (ofLp x) (ofLp y), toLp_neg]

theorem cross_frameVector (p q : Space) (X Y : Fin 3 → ℝ)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    cross (frameVector p q X) (frameVector p q Y) = frameVector p q (_root_.crossProduct X Y) := by
  have hp2 : ‖p‖^2 = 1 := by simpa only [real_inner_self_eq_norm_sq] using hp
  have hq2 : ‖q‖^2 = 1 := by simpa only [real_inner_self_eq_norm_sq] using hq
  have hqp : ⟪q,p⟫_ℝ = 0 := (real_inner_comm _ _).trans hpq
  have hpn : cross p (cross p q) = -q := by rw [EulerPacketCrossProduct.cross_cross, hpq, hp2, zero_smul, one_smul, zero_sub]
  have hqn : cross q (cross p q) = p := by
    rw [cross_swap q p]
    change (crossBilinear q) (-(cross q p)) = p
    rw [map_neg]
    change -(cross q (cross q p)) = p
    rw [EulerPacketCrossProduct.cross_cross, hqp, hq2, zero_smul, one_smul, zero_sub, neg_neg]
  have hnp : cross (cross p q) p = q := by rw [cross_swap p (cross p q), hpn, neg_neg]
  have hnq : cross (cross p q) q = -p := by rw [cross_swap q (cross p q), hqn]
  simp [frameVector, _root_.cross_apply, cross_add_left, cross_add_right, cross_smul_left, cross_smul_right,
    cross_same, hpn, hqn, hnp, hnq, cross_swap p q]
  module

theorem frameVector_inner (p q z : Space) (X : Fin 3 → ℝ) :
    ⟪frameVector p q X,z⟫_ℝ =
      X 0*frameCoordinates p q z 0+X 1*frameCoordinates p q z 1+X 2*frameCoordinates p q z 2 := by
  dsimp [frameVector, frameCoordinates, frame]
  simp only [inner_add_left, real_inner_smul_left]

/-- Cross-product and orientation errors cannot be hidden in a coordinate
model: the triple product equals the actual oriented-frame expression. -/
theorem cross_inner_coordinates (p q x y z : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    ⟪cross x y,z⟫_ℝ =
      (_root_.crossProduct (frameCoordinates p q x) (frameCoordinates p q y)) 0*frameCoordinates p q z 0+
      (_root_.crossProduct (frameCoordinates p q x) (frameCoordinates p q y)) 1*frameCoordinates p q z 1+
      (_root_.crossProduct (frameCoordinates p q x) (frameCoordinates p q y)) 2*frameCoordinates p q z 2 := by
  calc
    _ = ⟪cross (frameVector p q (frameCoordinates p q x))
        (frameVector p q (frameCoordinates p q y)),z⟫_ℝ := by
      rw [frameVector_coordinates p q x hp hq hpq, frameVector_coordinates p q y hp hq hpq]
    _ = _ := by rw [cross_frameVector p q _ _ hp hq hpq, frameVector_inner]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketFrameRenewalAlgebra.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Exact scaled cross and pressure algebra used by physical frame renewal. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerPacketRay EulerPacketFrameStability

theorem velocityNumerator_homogeneous (A : Fin 3 → Fin 3 → ℝ)
    (P Q N U V W : ℝ) (hV : V ≠ 0) :
    velocityNumerator A P Q N U V W =
      V*velocityNumerator A P Q N (U/V) 1 (W/V) := by
  unfold velocityNumerator
  field_simp

theorem scaling_cross_flux {a : ℝ} (ha : a ≠ 0) (s₀ ε : ℝ)
    (M : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) (hV : V 1 ≠ 0) :
    (∑ i : Fin 3,
      (_root_.crossProduct (fun j => s₀*rayScale ε j*R j) (fun j => velocityScale ε j*V j)) i *
        (∑ j : Fin 3, M i j*(velocityScale ε j*V j))) =
      s₀*a*(V 1)^2*frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
        (rowAction (scaledVelocityEntry a ε M) 0 (V 0/V 1) (V 2/V 1))
        (rowAction (scaledVelocityEntry a ε M) 1 (V 0/V 1) (V 2/V 1))
        (rowAction (scaledVelocityEntry a ε M) 2 (V 0/V 1) (V 2/V 1)) := by
  norm_num [Fin.sum_univ_three, _root_.cross_apply, velocityScale, rayScale,
    scaledVelocityEntry, frameCrossNumerator, rowAction, Fin.ext_iff,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  field_simp
  ring

theorem scaling_pressure_ratio {a : ℝ} (ha : a ≠ 0) (s₀ ε : ℝ)
    (M : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) (hV : V 1 ≠ 0) :
    (∑ i : Fin 3, (s₀*rayScale ε i*R i)*(∑ j : Fin 3, M i j*(velocityScale ε j*V j))) =
      s₀*a*(V 1)*velocityNumerator (scaledVelocityEntry a ε M)
        (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1) := by
  rw [scaling_flux ha, velocityNumerator_homogeneous _ _ _ _ _ _ _ hV]
  ring

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalFrameRenewal.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The source's next-frame scalar formulas represent the actual normalized
physical ray and velocity.  Orientation, physical norms, and pressure
numerators are identified exactly before any quantitative estimate is used.
-/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketCrossProduct
  EulerPacketRay EulerPacketFrameStability InnerProductSpace ContinuousLinearMap

theorem physical_pressure_ratio (M : Space →L[ℝ] Space) (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ : ℝ} (ha : a ≠ 0) (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    ⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      s₀*a*V 1*velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1) := by
  rw [← movingFlux_eq M m v r w _ hm hv hmv, movingFlux_scaling M m v r w ha hs₀ hε,
    velocityNumerator_homogeneous _ _ _ _ _ _ _ hV]
  dsimp only
  ring

theorem physical_cross_ratio (M : Space →L[ℝ] Space) (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ : ℝ} (ha : a ≠ 0) (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hV : scaledVelocity m v w t₀ a ε τ 1 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
        M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      s₀*a*(V 1)^2*frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
        (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
        (rowAction A 2 (V 0/V 1) (V 2/V 1)) := by
  let p := unit (m (physicalTime t₀ a ε τ))
  let q := unit (v (physicalTime t₀ a ε τ))
  have hp : ⟪p,p⟫_ℝ = 1 := unit_inner_self hm
  have hq : ⟪q,q⟫_ℝ = 1 := unit_inner_self hv
  have hpq : ⟪p,q⟫_ℝ = 0 := unit_inner_zero hmv
  have hact (i : Fin 3) : frameCoordinates p q (M (w (physicalTime t₀ a ε τ))) i =
      ∑ j : Fin 3, frameMatrix M p q i j*movingVelocity m v w (physicalTime t₀ a ε τ) j :=
    (frame_action M p q (w (physicalTime t₀ a ε τ)) hp hq hpq i).symm
  have hc : ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
      M (w (physicalTime t₀ a ε τ))⟫_ℝ =
      ∑ i : Fin 3, (_root_.crossProduct (movingRay m v r (physicalTime t₀ a ε τ))
        (movingVelocity m v w (physicalTime t₀ a ε τ))) i *
          (∑ j : Fin 3, frameMatrix M p q i j*movingVelocity m v w (physicalTime t₀ a ε τ) j) := by
    have h := cross_inner_coordinates p q (r (physicalTime t₀ a ε τ))
      (w (physicalTime t₀ a ε τ)) (M (w (physicalTime t₀ a ε τ))) hp hq hpq
    simp only [hact] at h
    have hR : frameCoordinates p q (r (physicalTime t₀ a ε τ)) =
        movingRay m v r (physicalTime t₀ a ε τ) := rfl
    have hW : frameCoordinates p q (w (physicalTime t₀ a ε τ)) =
        movingVelocity m v w (physicalTime t₀ a ε τ) := rfl
    rw [hR, hW] at h
    simpa only [Fin.sum_univ_three] using h
  rw [hc]
  have hR : movingRay m v r (physicalTime t₀ a ε τ) =
      fun j => s₀*rayScale ε j*scaledRay m v r s₀ t₀ a ε τ j :=
    funext fun j => (scaledRay_restore m v r hs₀ hε j).symm
  have hW : movingVelocity m v w (physicalTime t₀ a ε τ) =
      fun j => velocityScale ε j*scaledVelocity m v w t₀ a ε τ j :=
    funext fun j => (scaledVelocity_restore m v w hε j).symm
  rw [hR, hW]
  exact scaling_cross_flux ha s₀ ε (frameMatrix M p q)
    (scaledRay m v r s₀ t₀ a ε τ) (scaledVelocity m v w t₀ a ε τ) hV

/-- Exact source (34) quantities for the actual next normalized frame. -/
theorem physical_frame_formulas (M : Space →L[ℝ] Space) (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ : ℝ} (ha : a ≠ 0) (hs₀ : 0 < s₀) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hr : r (physicalTime t₀ a ε τ) ≠ 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε τ 1) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    let D := rayDenominator ε (R 0) (R 1) (R 2)
    let E := velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1)
    let J := velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1)
    let C := frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
      (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
      (rowAction A 2 (V 0/V 1) (V 2/V 1))
    normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ))/a =
        J/(Real.sqrt D*Real.sqrt E) ∧
      normalizedTilt M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) =
        C/(J*Real.sqrt E) := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
  let D := rayDenominator ε (R 0) (R 1) (R 2)
  let E := velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1)
  let J := velocityNumerator A (R 0) (R 1) (R 2) (V 0/V 1) 1 (V 2/V 1)
  let C := frameCrossNumerator ε (R 0) (R 1) (R 2) (V 0/V 1) (V 2/V 1)
    (rowAction A 0 (V 0/V 1) (V 2/V 1)) (rowAction A 1 (V 0/V 1) (V 2/V 1))
    (rowAction A 2 (V 0/V 1) (V 2/V 1))
  change normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ))/a =
      J/(Real.sqrt D*Real.sqrt E) ∧
    normalizedTilt M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) = C/(J*Real.sqrt E)
  have hs₀ne := ne_of_gt hs₀
  have hVne : V 1 ≠ 0 := ne_of_gt hV
  have hEpos : 0 < E := velocityDenominator_pos ε (V 0/V 1) (V 2/V 1)
  have hrootE : Real.sqrt E ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hEpos)
  have hDne : D ≠ 0 := scaled_denominator_ne_zero m v r hs₀ne hε hm hv hmv hr
  have hDpos : 0 < D := by
    have hD0 : 0 ≤ D := by dsimp [D, rayDenominator]; positivity
    exact lt_of_le_of_ne hD0 (Ne.symm hDne)
  have hrootD : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hDpos)
  have hrn : ‖r (physicalTime t₀ a ε τ)‖ = s₀*Real.sqrt D := by
    simpa only [abs_of_pos hs₀] using scaledRay_norm m v r hs₀ne hε hm hv hmv
  have hwn : ‖w (physicalTime t₀ a ε τ)‖ = V 1*Real.sqrt E := by
    simpa only [abs_of_pos hV, E, V, velocityDirectionNormSq, velocityDenominator] using
      scaledVelocity_norm_ratio m v w hε hm hv hmv hVne
  have hw : w (physicalTime t₀ a ε τ) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hwn
    exact (mul_ne_zero hVne hrootE) hwn.symm
  have hflux : ⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ = s₀*a*V 1*J :=
    physical_pressure_ratio M m v r w ha hs₀ne hε hm hv hmv hVne
  have hcross : ⟪cross (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)),
      M (w (physicalTime t₀ a ε τ))⟫_ℝ = s₀*a*(V 1)^2*C :=
    physical_cross_ratio M m v r w ha hs₀ne hε hm hv hmv hVne
  constructor
  · rw [normalizedCoupling_eq, hflux, hrn, hwn]
    field_simp
  · by_cases hJ : J = 0
    · have hz : normalizedCoupling M (r (physicalTime t₀ a ε τ)) (w (physicalTime t₀ a ε τ)) = 0 := by
        rw [normalizedCoupling_eq, hflux, hJ, mul_zero, zero_div]
      simp only [normalizedTilt, hz, hJ, zero_mul, div_zero]
    · have hfluxne : ⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ ≠ 0 := by
        rw [hflux]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ne ha) hVne) hJ
      rw [normalizedTilt_eq M _ _ hr hw hfluxne, hflux, hcross, hwn]
      field_simp

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketActualFrameEstimates.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The quantified source frame-renewal bounds concern the actual normalized
physical vectors.  The third ratio is eliminated using actual tangency,
and the scalar estimate is transported through the checked exact formulas.
-/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketRay EulerPacketFrameStability
  EulerPacketFrameQuantitative InnerProductSpace

theorem thirdRatio_from_pairing (R V : Fin 3 → ℝ) (hN : R 2 ≠ 0) (hV : V 1 ≠ 0)
    (hpair : R 0*V 0+R 1*V 1+R 2*V 2 = 0) :
    V 2/V 1 = velocityThird (R 0) (R 1) (R 2) (V 0/V 1) 1 := by
  unfold velocityThird
  apply (eq_div_iff hN).mpr
  field_simp
  linarith only [hpair]

theorem physical_frame_renewal_order40 (M : Space →L[ℝ] Space) (m v r w : ℝ → Space)
    {s₀ t₀ a ε σ y Θ K e : ℝ} {Z Z₁ : ℝ → ℝ}
    (ha : a ≠ 0) (hs₀ : 0 < s₀) (hε : 0 < ε)
    (hm : m (physicalTime t₀ a ε (y⁻¹/σ)) ≠ 0)
    (hv : v (physicalTime t₀ a ε (y⁻¹/σ)) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε (y⁻¹/σ)),v (physicalTime t₀ a ε (y⁻¹/σ))⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε (y⁻¹/σ)),w (physicalTime t₀ a ε (y⁻¹/σ))⟫_ℝ = 0)
    (hV : 0 < scaledVelocity m v w t₀ a ε (y⁻¹/σ) 1)
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hy : 0 < y) (hysmall : y ≤ 1/2)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e)
    (htΘ : y⁻¹/σ ≤ Θ) (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : |scaledRay m v r s₀ t₀ a ε (y⁻¹/σ) 0-(y⁻¹)^2| ≤ 800*e*Θ^5)
    (hQ : |scaledRay m v r s₀ t₀ a ε (y⁻¹/σ) 1+2*σ*y⁻¹| ≤ 800*e*Θ^5)
    (hN : |scaledRay m v r s₀ t₀ a ε (y⁻¹/σ) 2-1| ≤ 800*e*Θ^5)
    (hratio : |scaledVelocity m v w t₀ a ε (y⁻¹/σ) 0/scaledVelocity m v w t₀ a ε (y⁻¹/σ) 1+
      Z₁ (y⁻¹/σ)/Z (y⁻¹/σ)| ≤ 10*(K*e*Θ^29))
    (hA : ∀ i j, |scaledAction M m v a ε (physicalTime t₀ a ε (y⁻¹/σ)) i j-
      idealVelocityEntry (σ^2) i j| ≤ 3*e) :
    |normalizedCoupling M (r (physicalTime t₀ a ε (y⁻¹/σ))) (w (physicalTime t₀ a ε (y⁻¹/σ)))/a-1| ≤
      y^4+σ^2*y^2+8*σ*y^3+30000000*K*e*Θ^40 ∧
    |(y⁻¹)^2*normalizedTilt M (r (physicalTime t₀ a ε (y⁻¹/σ))) (w (physicalTime t₀ a ε (y⁻¹/σ)))-1| ≤
      1500*σ+30000000*K*e*Θ^40 := by
  let R := scaledRay m v r s₀ t₀ a ε (y⁻¹/σ)
  let V := scaledVelocity m v w t₀ a ε (y⁻¹/σ)
  have hp := scaled_power_le hΘ hK he (by decide : 5 ≤ 40)
  have hρ : 800*e*Θ^5 ≤ 1/2 := by nlinarith only [hsmall, hp]
  have hNne : R 2 ≠ 0 := by
    have hh := (abs_le.mp hN).1
    change -(800*e*Θ^5) ≤ R 2-1 at hh
    linarith only [hh, hρ]
  have hr : r (physicalTime t₀ a ε (y⁻¹/σ)) ≠ 0 := by
    intro hz
    apply hNne
    simp only [R, scaledRay, movingRay, hz, inner_zero_right, zero_div]
  have hpair := scaled_pairing_zero m v r w (ne_of_gt hs₀) (ne_of_gt hε) hm hv hmv hrw
  have hthird := thirdRatio_from_pairing R V hNne (ne_of_gt hV) hpair
  have hform := physical_frame_formulas M m v r w ha hs₀ (ne_of_gt hε) hm hv hmv hr hV
  have hbound := frame_renewal_order40 hσ hσsmall hy hysmall hΘ hK he hε.le hεe htΘ hsmall
    hZ hfluxZ hZ0 hZ₁0 hP hQ hN hratio hA
  dsimp only at hbound hform
  rw [← hthird] at hbound
  constructor
  · rw [hform.1]
    exact hbound.1
  · rw [hform.2]
    simpa only [mul_div_assoc] using hbound.2

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketIdealSize.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Uniform comparison of ideal primary sizes before target.  This follows
from the actual scalar equation's prefix and weighted monotonicity.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketGrowth

def idealPrimarySize (σ : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (1+(σ^2*t^2)^2)*Z t

theorem quadratic_weight_sqrt {p : ℝ} (hp : 0 ≤ p) :
    Real.sqrt (1+p^2) ≤ 1+p ∧ 1+p ≤ 2*Real.sqrt (1+p^2) := by
  constructor
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hp]⟩
  · have h1 : 1 ≤ Real.sqrt (1+p^2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p])
    have hp' : p ≤ Real.sqrt (1+p^2) := Real.le_sqrt_of_sq_le (by linarith)
    linarith only [h1, hp']

theorem equation30_polynomial_size_monotone {σ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) :
    MonotoneOn (fun t => (1+σ^2*t^2)*Z t) (Ici 0) := by
  have hpos := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hpre := equation30_prefix_monotone hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hpost := equation30_weighted_monotone hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hcut : 0 < 1/σ := by positivity
  have hpreW : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1/σ → (1+σ^2*s^2)*Z s ≤ (1+σ^2*t^2)*Z t := by
    intro s t hs hst ht
    have ht0 := hs.trans hst
    have hz := hpre ⟨hs, hst.trans ht⟩ ⟨ht0, ht⟩ hst
    have hpow : s^2 ≤ t^2 := (sq_le_sq₀ hs ht0).mpr hst
    have hcoef : 1+σ^2*s^2 ≤ 1+σ^2*t^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hpow (sq_nonneg σ)]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans
      (mul_le_mul_of_nonneg_right hcoef (hpos t ht0).le)
  have hpostW : ∀ s t, 1/σ ≤ s → s ≤ t → (1+σ^2*s^2)*Z s ≤ (1+σ^2*t^2)*Z t := by
    intro s t hs hst
    have hs0 := hcut.trans_le hs
    have ht := hs.trans hst
    have ht0 := hs0.le.trans hst
    have hz := hpost hs ht hst
    have hss : 1 ≤ σ*s := by have hh := (div_le_iff₀ hσ).mp hs; nlinarith only [hh]
    have hst' : 1 ≤ σ*t := by have hh := (div_le_iff₀ hσ).mp ht; nlinarith only [hh]
    have hproduct : 1 ≤ (σ*s)*(σ*t) := by
      simpa only [one_mul] using mul_le_mul hss hst' zero_le_one (le_trans zero_le_one hss)
    have hpositive : 0 ≤ (t-s)*(σ^2*s*t-1) :=
      mul_nonneg (sub_nonneg.mpr hst) (by nlinarith only [hproduct])
    have hcoef : t*(1+σ^2*s^2) ≤ s*(1+σ^2*t^2) := by nlinarith only [hpositive]
    have h1 := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+σ^2*s^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcoef (hpos t ht0).le
    apply (mul_le_mul_iff_right₀ hs0).mp
    nlinarith only [h1, h2]
  intro s hs t _ht hst
  by_cases htpre : t ≤ 1/σ
  · exact hpreW s t hs hst htpre
  · have htpost : 1/σ ≤ t := le_of_not_ge htpre
    by_cases hspre : s ≤ 1/σ
    · exact (hpreW s (1/σ) hs hspre le_rfl).trans (hpostW (1/σ) t le_rfl htpost)
    · exact hpostW s t (le_of_not_ge hspre) hst

/-- The ideal physical primary size is bounded by twice its later size,
uniformly in the initial nonnegative scalar slope. -/
theorem equation30_ideal_size_comparison {σ s t : ℝ} {Z Z₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0) (hs : 0 ≤ s) (hst : s ≤ t) :
    idealPrimarySize σ Z s ≤ 2*idealPrimarySize σ Z t := by
  have hpos := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hmono := equation30_polynomial_size_monotone hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hs (hs.trans hst) hst
  have hws := (quadratic_weight_sqrt (show 0 ≤ σ^2*s^2 by positivity)).1
  have hwt := (quadratic_weight_sqrt (show 0 ≤ σ^2*t^2 by positivity)).2
  have h1 := mul_le_mul_of_nonneg_right hws (hpos s hs).le
  have h2 := mul_le_mul_of_nonneg_right hwt (hpos t (hs.trans hst)).le
  unfold idealPrimarySize
  nlinarith only [h1, hmono, h2]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketSizeComparison.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Uniform comparison between actual and ideal physical primary sizes. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketRay EulerPacketFrameStability EulerPacketFrameQuantitative
  InnerProductSpace

theorem scalar_size_comparison {s₀ D D₀ E V Z : ℝ}
    (hs₀ : 0 ≤ s₀) (hD₀ : 1 ≤ D₀) (hD : |D-D₀| ≤ 1/2)
    (hElo : 1 ≤ E) (hEup : E ≤ 2) (hZ : 0 < Z) (hV : |V-Z| ≤ Z/2) :
    s₀*Real.sqrt D₀*Z/4 ≤ s₀*Real.sqrt D*V*Real.sqrt E ∧
      s₀*Real.sqrt D*V*Real.sqrt E ≤ 8*s₀*Real.sqrt D₀*Z := by
  have hd := abs_le.mp hD
  have hv := abs_le.mp hV
  have hDp : 0 < D := by linarith only [hd.1, hD₀]
  have hD₀p : 0 ≤ D₀ := by linarith only [hD₀]
  have hVlo : Z/2 ≤ V := by linarith only [hv.1]
  have hVup : V ≤ 2*Z := by linarith only [hv.2, hZ]
  have hVp : 0 ≤ V := by linarith only [hVlo, hZ]
  have hrootD : Real.sqrt D₀/2 ≤ Real.sqrt D := by
    have hh : Real.sqrt D₀ ≤ 2*Real.sqrt D := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith only [Real.sq_sqrt hDp.le, hd.1, hD₀]⟩
    linarith only [hh]
  have hrootD' : Real.sqrt D ≤ 2*Real.sqrt D₀ := Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith only [Real.sq_sqrt hD₀p, hd.2, hD₀]⟩
  have hrootE : 1 ≤ Real.sqrt E := Real.one_le_sqrt.mpr hElo
  have hrootE' : Real.sqrt E ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hEup]⟩
  have hlower := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hrootD hs₀) hVlo (by positivity) (by positivity))
    hrootE (by norm_num : (0:ℝ) ≤ 1) (by positivity)
  have hupper := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hrootD' hs₀) hVup hVp (by positivity))
    hrootE' (Real.sqrt_nonneg E) (by positivity)
  constructor <;> nlinarith only [hlower, hupper]

/-- The actual primary size lies between fixed multiples of its ideal
size under the same quantitative ray and relative-state estimates already
proved for propagation. -/
theorem physical_size_comparison_order40 (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ Θ K e P₀ Q₀ r₀ Z : ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e)
    (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hP₀ : |P₀| ≤ Θ^2) (hQ₀ : |Q₀| ≤ 2*Θ^2) (hr₀ : |r₀| ≤ 4) (hZ : 0 < Z)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0-P₀| ≤ 800*e*Θ^5)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1-Q₀| ≤ 800*e*Θ^5)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5)
    (hVrel : |scaledVelocity m v w t₀ a ε τ 1/Z-1| ≤ K*e*Θ^29)
    (hratio : |scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1-r₀| ≤ 10*(K*e*Θ^29)) :
    s₀*Real.sqrt (1+P₀^2)*Z/4 ≤ ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ ∧
      ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ ≤ 8*s₀*Real.sqrt (1+P₀^2)*Z := by
  let R := scaledRay m v r s₀ t₀ a ε τ
  let V := scaledVelocity m v w t₀ a ε τ
  let ρ := 800*e*Θ^5
  let η := K*e*Θ^29
  let A := K*e*Θ^40
  have hK0 : 0 ≤ K := by linarith
  have hΘ0 : 0 ≤ Θ := by linarith
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA : 1000000*A ≤ 1 := by simpa only [A, mul_assoc] using hsmall
  have hp (n : ℕ) (hn : n ≤ 40) : e*Θ^n ≤ A := scaled_power_le hΘ hK he hn
  have hηA : η ≤ A := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ (by decide : 29 ≤ 40))
      (mul_nonneg hK0 he)
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ : ρ ≤ 1/2 := by have hh := hp 5 (by decide); dsimp [ρ]; nlinarith only [hh, hA]
  have hη0 : 0 ≤ η := by dsimp [η]; positivity
  have hη : η ≤ 1/2 := by linarith only [hηA, hA]
  have he1 : e ≤ 1 := by have hh := hp 0 (by decide); norm_num at hh; linarith only [hh, hA]
  have hε1 : ε ≤ 1 := hεe.trans he1
  have hε2e : ε^2 ≤ e := by nlinarith only [hε, hε1, hεe]
  have hε4 : ε^2*Θ^4 ≤ A :=
    (mul_le_mul_of_nonneg_right hε2e (pow_nonneg hΘ0 4)).trans (hp 4 (by decide))
  have hVdiff : |V 1-Z| ≤ Z/2 := by
    have hrel : |V 1/Z-1| ≤ 1/2 := hVrel.trans hη
    have hid : V 1/Z-1 = (V 1-Z)/Z := by field_simp
    rw [hid, abs_div, abs_of_pos hZ] at hrel
    have hh := (div_le_iff₀ hZ).mp hrel
    nlinarith only [hh]
  have hVp : 0 < V 1 := by have hh := (abs_le.mp hVdiff).1; linarith only [hh, hZ]
  have hNne : R 2 ≠ 0 := by
    have hh := (abs_le.mp hN).1
    change -ρ ≤ R 2-1 at hh
    linarith only [hh, hρ]
  have hpair := scaled_pairing_zero m v r w (ne_of_gt hs₀) (ne_of_gt hε) hm hv hmv hrw
  have hthird := thirdRatio_from_pairing R V hNne (ne_of_gt hVp) hpair
  obtain ⟨hrabs, _, hwabs, _⟩ := third_ratio_error hΘ hρ0 hρ hη0 hη hP₀ hQ₀ hP hQ hN hr₀ hratio
  rw [← hthird] at hwabs
  have hE := velocity_direction_norm_bound (ε := ε) hΘ hrabs hwabs
  have hEup : velocityDirectionNormSq ε (V 0/V 1) (V 2/V 1) ≤ 2 := by
    nlinarith only [hE.2, hε4, hA]
  obtain ⟨_, _, _, _, _, _, hDD⟩ := ray_geometric_bounds (ε := ε) (U := V 0/V 1) (V := 1)
    hΘ hρ0 hρ hP₀ hQ₀ hP hQ hN
  have hDsmall : |rayDenominator ε (R 0) (R 1) (R 2)-(1+P₀^2)| ≤ 1/2 := by
    have hp7 := hp 7 (by decide)
    dsimp [ρ] at hDD
    nlinarith only [hDD, hp7, hε4, hA]
  have hb := scalar_size_comparison hs₀.le (show 1 ≤ 1+P₀^2 by nlinarith [sq_nonneg P₀])
    hDsmall hE.1 hEup hZ hVdiff
  have hid := physical_primary_size m v r w hs₀ (ne_of_gt hε) hm hv hmv hVp
  rw [hid]
  exact hb

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketBeforeTargetSize.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The before-target part of the physical primary-size estimate.  The input
is the actual ray and velocity error already obtained from the physical
equations, and the comparison function solves the scalar reference ODE.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketGrowth EulerPacketFrameStability InnerProductSpace

theorem physical_ideal_size_comparison_order40 (m v r w : ℝ → Space)
    {s₀ t₀ a ε τ Θ K e σ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ), v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ), w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e)
    (hsmall : 1000000*K*e*Θ^40 ≤ 1) (hτ : 1 ≤ τ) (hτΘ : τ ≤ Θ)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : |scaledRay m v r s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ 800*e*Θ^5)
    (hQ : |scaledRay m v r s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ 800*e*Θ^5)
    (hN : |scaledRay m v r s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5)
    (hVrel : |scaledVelocity m v w t₀ a ε τ 1/Z τ-1| ≤ K*e*Θ^29)
    (hratio : |scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1+Z₁ τ/Z τ|
      ≤ 10*(K*e*Θ^29)) :
    s₀*idealPrimarySize σ Z τ/4 ≤ ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ ∧
      ‖r (physicalTime t₀ a ε τ)‖*‖w (physicalTime t₀ a ε τ)‖ ≤ 8*s₀*idealPrimarySize σ Z τ := by
  have hτ0 : 0 ≤ τ := by linarith only [hτ]
  have hΘ0 : 0 ≤ Θ := by linarith only [hΘ]
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  have hτ2 : τ^2 ≤ Θ^2 := (sq_le_sq₀ hτ0 hΘ0).mpr hτΘ
  have hP₀ : |σ^2*τ^2| ≤ Θ^2 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg σ) (sq_nonneg τ))]
    exact (mul_le_mul_of_nonneg_right hσ2 (sq_nonneg τ)).trans (by simpa using hτ2)
  have hQ₀ : |-2*σ^2*τ| ≤ 2*Θ^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg σ), abs_of_nonneg hτ0]
    norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hh := mul_le_mul_of_nonneg_right hσ2 hτ0
    nlinarith only [hh, hτΘ, sq_nonneg (Θ-1), hΘ]
  have hzpos := equation30_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0 τ hτ0
  have hslope := equation30_primary_logderivative_bound hσ hσsmall hZ hfluxZ hZ0 hZ₁0 τ hτ
  have hr₀ : |-Z₁ τ/Z τ| ≤ 4 := by simpa only [neg_div, abs_neg] using hslope
  have hr' : |scaledVelocity m v w t₀ a ε τ 0/scaledVelocity m v w t₀ a ε τ 1-(-Z₁ τ/Z τ)|
      ≤ 10*(K*e*Θ^29) := by simpa only [neg_div, sub_neg_eq_add] using hratio
  obtain ⟨hl, hu⟩ := physical_size_comparison_order40 m v r w hs₀ hε hm hv hmv hrw
    hΘ hK he hεe hsmall hP₀ hQ₀ hr₀ hzpos hP hQ hN hVrel hr'
  constructor <;> dsimp only [idealPrimarySize] <;> nlinarith only [hl, hu]

/-- Every controlled neighboring primary before target is bounded by a
fixed multiple of the center's actual target size.  All comparisons use
the same genuine scalar ODE solution, including its initial slope. -/
theorem physical_before_target_size_bound {α : Type*} (center : α)
    (m v r w : α → ℝ → Space) {s₀ t₀ a ε T Θ K e σ : ℝ} {Z Z₁ : ℝ → ℝ}
    (hs₀ : 0 < s₀) (hε : 0 < ε) (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hT : 1 ≤ T) (hTΘ : T ≤ Θ) (hΘ : 1 ≤ Θ) (hK : 1 ≤ K) (he : 0 ≤ e) (hεe : ε ≤ e)
    (hsmall : 1000000*K*e*Θ^40 ≤ 1)
    (hm : ∀ ξ τ, τ ∈ Icc 1 T → m ξ (physicalTime t₀ a ε τ) ≠ 0)
    (hv : ∀ ξ τ, τ ∈ Icc 1 T → v ξ (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ∀ ξ τ, τ ∈ Icc 1 T →
      ⟪m ξ (physicalTime t₀ a ε τ), v ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ∀ ξ τ, τ ∈ Icc 1 T →
      ⟪r ξ (physicalTime t₀ a ε τ), w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hP : ∀ ξ τ, τ ∈ Icc 1 T →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ 800*e*Θ^5)
    (hQ : ∀ ξ τ, τ ∈ Icc 1 T →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ 800*e*Θ^5)
    (hN : ∀ ξ τ, τ ∈ Icc 1 T →
      |scaledRay (m ξ) (v ξ) (r ξ) s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5)
    (hVrel : ∀ ξ τ, τ ∈ Icc 1 T →
      |scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 1/Z τ-1| ≤ K*e*Θ^29)
    (hratio : ∀ ξ τ, τ ∈ Icc 1 T →
      |scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 0/scaledVelocity (m ξ) (v ξ) (w ξ) t₀ a ε τ 1+Z₁ τ/Z τ|
        ≤ 10*(K*e*Θ^29)) :
    ∀ ξ τ, τ ∈ Icc 1 T →
      ‖r ξ (physicalTime t₀ a ε τ)‖*‖w ξ (physicalTime t₀ a ε τ)‖ ≤
        64*(‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖) := by
  have hcomparison (ξ : α) (τ : ℝ) (hτ : τ ∈ Icc 1 T) :=
    physical_ideal_size_comparison_order40 (m ξ) (v ξ) (r ξ) (w ξ) hs₀ hε hσ hσsmall
      (hm ξ τ hτ) (hv ξ τ hτ) (hmv ξ τ hτ) (hrw ξ τ hτ)
      hΘ hK he hεe hsmall hτ.1 (hτ.2.trans hTΘ) hZ hfluxZ hZ0 hZ₁0
      (hP ξ τ hτ) (hQ ξ τ hτ) (hN ξ τ hτ) (hVrel ξ τ hτ) (hratio ξ τ hτ)
  have htarget := (hcomparison center T ⟨hT, le_rfl⟩).1
  intro ξ τ hτ
  have hcurrent := (hcomparison ξ τ hτ).2
  have hideal := equation30_ideal_size_comparison hσ hσsmall hZ hfluxZ hZ0 hZ₁0
    (by linarith only [hτ.1] : 0 ≤ τ) hτ.2
  have hh := mul_le_mul_of_nonneg_left hideal hs₀.le
  nlinarith only [htarget, hcurrent, hh]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketScalarUniqueness.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Uniqueness of the actual scalar comparison equation, including its state. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketGrowth EulerPacketExistence

/-- The scalar equation and its initial state determine both state
components on the forward half-line.  This lets independently constructed
neighbor comparisons use one common reference. -/
theorem equation30_state_eq_of_initial
    {σ : ℝ} {Z Z₁ W W₁ : ℝ → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hW : ∀ t, 0 ≤ t → HasDerivAt W (W₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
      (2*(1-σ^2*(σ^2*t^2))*Z t) t)
    (hfluxW : ∀ t, 0 ≤ t → HasDerivAt (fun s => (1+(σ^2*s^2)^2)*W₁ s)
      (2*(1-σ^2*(σ^2*t^2))*W t) t)
    (hi : Z 0 = W 0) (hi₁ : Z₁ 0 = W₁ 0) :
    ∀ t, 0 ≤ t → Z t = W t ∧ Z₁ t = W₁ t := by
  have hσ2 : σ^2 ≤ 1 := by nlinarith only [hσ, hσsmall]
  obtain ⟨F, F₁, hF0, hF₁0, hF, hfluxF⟩ := equation30_exists_global (sq_nonneg σ) hσ2 1 0
  intro t ht
  have hdiff : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun x => Z x-W x) (Z₁ s-W₁ s) s := by
    intro s hs
    exact (hZ s hs.1).sub (hW s hs.1)
  have hfluxdiff : ∀ s ∈ Icc 0 t,
      HasDerivAt (fun x => (1+(σ^2*x^2)^2)*(Z₁ x-W₁ x))
        (2*(1-σ^2*(σ^2*s^2))*(Z s-W s)) s := by
    intro s hs
    convert! (hfluxZ s hs.1).sub (hfluxW s hs.1) using 1
    · ext x
      dsimp only [Pi.sub_apply]
      ring
    · ring
  have hb := equation30_relative_propagator hσ hσsmall (le_max_left 1 t)
    (by norm_num : (0:ℝ) ≤ 0) ht (le_max_right 1 t)
    (fun s _ => hF s) (fun s _ => hfluxF s) hF0 hF₁0 hdiff hfluxdiff
  simp only [hi, hi₁, sub_self, abs_zero, add_zero, mul_zero] at hb
  have hz : |Z t-W t| = 0 := by linarith only [hb, abs_nonneg (Z t-W t), abs_nonneg (Z₁ t-W₁ t)]
  have hz₁ : |Z₁ t-W₁ t| = 0 := by linarith only [hb, abs_nonneg (Z t-W t), abs_nonneg (Z₁ t-W₁ t)]
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hz), sub_eq_zero.mp (abs_eq_zero.mp hz₁)⟩

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalFamily.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Uniform neighboring amplification and before-target size control from the
actual physical equations.  The scalar reference is shared by uniqueness,
so its choice is independent of the physical label.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  InnerProductSpace ContinuousLinearMap

theorem physical_family_amplification_and_size {α : Type*} (center : α)
    {B B₁ : ℝ → Space →L[ℝ] Space} {M E : α → ℝ → Space →L[ℝ] Space}
    {m v : ℝ → Space} {r w : α → ℝ → Space}
    {c s₀ t₀ a ε σ Θ T G d lam : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT0 : 1 ≤ T) (hT : T ≤ Θ)
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : 0 < s₀) (hlam : 0 ≤ lam)
    (hsmall : 1000000*neighborStabilityConstant*(16*(ε*Θ*(4*G)^2+d))*Θ^40 ≤ 1)
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S)
    (hMc : ∀ ξ, ContinuousOn (M ξ) S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t)+
      (2*⟪m t,(B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t)
    (hrd : ∀ ξ t, t ∈ S → HasDerivWithinAt (r ξ) (-(M ξ t).adjoint (r ξ t)) S t)
    (hwd : ∀ ξ t, t ∈ S → HasDerivWithinAt (w ξ) (-(M ξ t) (w ξ t)+
      (2*⟪r ξ t,(M ξ t) (w ξ t)⟫_ℝ/‖r ξ t‖^2) • r ξ t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t,v t⟫_ℝ = 0) (hrw0 : ∀ ξ, ⟪r ξ t₀,w ξ t₀⟫_ℝ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB₁ : ∀ t ∈ S, ‖B₁ t‖ ≤ G^2)
    (hE : ∀ ξ t, t ∈ S → ‖E ξ t‖ ≤ d)
    (hparent : ∀ ξ t, t ∈ S → M ξ t = B t+
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t))+E ξ t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a*σ^2)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a/ε^2)
    (hrInitial : ∀ ξ,
      norm3 (scaledRay m v (r ξ) s₀ t₀ a ε 0 0) (scaledRay m v (r ξ) s₀ t₀ a ε 0 1)
        (scaledRay m v (r ξ) s₀ t₀ a ε 0 2-1) ≤ 16*(ε*Θ*(4*G)^2+d))
    (hvelocityInitial : ∀ ξ, |scaledVelocity m v (w ξ) t₀ a ε 0 1-1|+
      |scaledVelocity m v (w ξ) t₀ a ε 0 0+lam| ≤ 16*(ε*Θ*(4*G)^2+d)) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
        (2*(1-σ^2*(σ^2*t^2))*F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
        (2*(1-σ^2*(σ^2*t^2))*Z t) t) ∧
      (∀ ξ τ, τ ∈ Icc 0 T →
        norm3 (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1) ≤ 800*e*Θ^5 ∧
        1/2 ≤ scaledRay m v (r ξ) s₀ t₀ a ε τ 2 ∧
        ⟪r ξ (physicalTime t₀ a ε τ), w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0) ∧
      (∀ ξ τ, τ ∈ Icc 0 T →
        |scaledVelocity m v (w ξ) t₀ a ε τ 1-Z τ|+
          |scaledVelocity m v (w ξ) t₀ a ε τ 0+Z₁ τ| ≤ 400000000*e*Θ^29*(1+lam)*F τ) ∧
      (∀ ξ τ, τ ∈ Icc 1 T →
        0 < scaledVelocity m v (w ξ) t₀ a ε τ 1 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 1/Z τ-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 0/scaledVelocity m v (w ξ) t₀ a ε τ 1+Z₁ τ/Z τ|
          ≤ 10*(neighborStabilityConstant*e*Θ^29)) ∧
      (∀ ξ τ, τ ∈ Icc 1 T →
        ‖r ξ (physicalTime t₀ a ε τ)‖*‖w ξ (physicalTime t₀ a ε τ)‖ ≤
          64*(‖r center (physicalTime t₀ a ε T)‖*‖w center (physicalTime t₀ a ε T)‖)) := by
  let e := 16*(ε*Θ*(4*G)^2+d)
  have hTpos : 0 < T := by linarith only [hT0]
  have hall (ξ : α) := physical_neighbor_stage_references hσ hσsmall hTpos hT ha hε hΘ hG hd
    (ne_of_gt hs₀) hlam hsmall hmap (hMc ξ) hBd hmd hvd (hrd ξ) (hwd ξ) hm0 hv0 hmv (hrw0 ξ)
    hB hB₁ (hE ξ) (hparent ξ) hb0 hk0 hh0 (hrInitial ξ) (hvelocityInitial ξ)
  obtain ⟨_, F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ, _, _⟩ := hall center
  have hcommon (ξ : α) :
      (∀ τ ∈ Icc 0 T,
        norm3 (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ)
          (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1) ≤ 800*e*Θ^5 ∧
        1/2 ≤ scaledRay m v (r ξ) s₀ t₀ a ε τ 2 ∧
        ⟪r ξ (physicalTime t₀ a ε τ), w ξ (physicalTime t₀ a ε τ)⟫_ℝ = 0) ∧
      (∀ τ ∈ Icc 0 T,
        |scaledVelocity m v (w ξ) t₀ a ε τ 1-Z τ|+
          |scaledVelocity m v (w ξ) t₀ a ε τ 0+Z₁ τ| ≤ 400000000*e*Θ^29*(1+lam)*F τ) ∧
      (∀ τ ∈ Icc 1 T,
        0 < scaledVelocity m v (w ξ) t₀ a ε τ 1 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 1/Z τ-1| ≤ neighborStabilityConstant*e*Θ^29 ∧
        |scaledVelocity m v (w ξ) t₀ a ε τ 0/scaledVelocity m v (w ξ) t₀ a ε τ 1+Z₁ τ/Z τ|
          ≤ 10*(neighborStabilityConstant*e*Θ^29)) := by
    obtain ⟨hray, F', F₁', Z', Z₁', hF0', hF₁0', hZ0', hZ₁0', hF', hZ', hfluxF', hfluxZ', herr, hrel⟩ := hall ξ
    have hFeq := equation30_state_eq_of_initial hσ hσsmall (fun t _ => hF' t) (fun t _ => hF t)
      (fun t _ => hfluxF' t) (fun t _ => hfluxF t) (hF0'.trans hF0.symm) (hF₁0'.trans hF₁0.symm)
    have hZeq := equation30_state_eq_of_initial hσ hσsmall (fun t _ => hZ' t) (fun t _ => hZ t)
      (fun t _ => hfluxZ' t) (fun t _ => hfluxZ t) (hZ0'.trans hZ0.symm) (hZ₁0'.trans hZ₁0.symm)
    refine ⟨hray, ?_, ?_⟩
    · intro τ hτ
      simpa only [(hFeq τ hτ.1).1, (hZeq τ hτ.1).1, (hZeq τ hτ.1).2] using herr τ hτ
    · intro τ hτ
      have ht0 : 0 ≤ τ := by linarith only [hτ.1]
      simpa only [(hZeq τ ht0).1, (hZeq τ ht0).2] using hrel τ hτ
  refine ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ,
    (fun ξ => (hcommon ξ).1), (fun ξ => (hcommon ξ).2.1), (fun ξ => (hcommon ξ).2.2), ?_⟩
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hεe : ε ≤ e := by
    have hg : 1 ≤ (4*G)^2 := by nlinarith only [hG, sq_nonneg (G-1)]
    have hc : 1 ≤ Θ*(4*G)^2 := by
      simpa only [one_mul] using mul_le_mul hΘ hg
        (by norm_num : (0:ℝ) ≤ 1) (by linarith only [hΘ] : 0 ≤ Θ)
    have hh := mul_le_mul_of_nonneg_left hc hε.le
    dsimp [e]
    nlinarith only [hh, hd, hε]
  have hK : 1 ≤ neighborStabilityConstant := (by norm_num : (1:ℝ) ≤ 1000000000).trans neighborStabilityConstant_ge
  have hsub : Icc (1:ℝ) T ⊆ Icc 0 T := fun _ ht => ⟨by linarith only [ht.1], ht.2⟩
  have htime {τ : ℝ} (hτ : τ ∈ Icc 1 T) : physicalTime t₀ a ε τ ∈ S :=
    hmap ⟨(hsub hτ).1, hτ.2.trans hT⟩
  have hrays (ξ : α) (τ : ℝ) (hτ : τ ∈ Icc 1 T) :
      |scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2| ≤ 800*e*Θ^5 ∧
      |scaledRay m v (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ)| ≤ 800*e*Θ^5 ∧
      |scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1| ≤ 800*e*Θ^5 := by
    have hh := ((hcommon ξ).1 τ (hsub hτ)).1
    unfold norm3 at hh
    have hqeq : scaledRay m v (r ξ) s₀ t₀ a ε τ 1-(-2*σ^2*τ) =
        scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ := by ring
    rw [hqeq]
    constructor
    · linarith only [hh, abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ),
        abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1)]
    constructor
    · linarith only [hh, abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2),
        abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 2-1)]
    · linarith only [hh, abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 0-σ^2*τ^2),
        abs_nonneg (scaledRay m v (r ξ) s₀ t₀ a ε τ 1+2*σ^2*τ)]
  exact physical_before_target_size_bound center (fun _ => m) (fun _ => v) r w
    hs₀ hε hσ hσsmall hT0 hT hΘ hK he hεe hsmall
    (fun _ _ hτ => hm0 _ (htime hτ)) (fun _ _ hτ => hv0 _ (htime hτ))
    (fun _ _ hτ => hmv _ (htime hτ)) (fun ξ τ hτ => ((hcommon ξ).1 τ (hsub hτ)).2.2)
    (fun t _ => hZ t) (fun t _ => hfluxZ t) hZ0 (by rw [hZ₁0]; exact hlam)
    (fun ξ τ hτ => (hrays ξ τ hτ).1) (fun ξ τ hτ => (hrays ξ τ hτ).2.1)
    (fun ξ τ hτ => (hrays ξ τ hτ).2.2) (fun ξ τ hτ => ((hcommon ξ).2.2 τ hτ).2.1)
    (fun ξ τ hτ => ((hcommon ξ).2.2 τ hτ).2.2)

end EulerPacketMovingFrame

end
