import ChaplyginBlowup.OpenAIGeometry.PrimaryFrame
import ChaplyginBlowup.OpenAIGeometry.Foundation

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketMovingRay.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! The physical ray ODE in the actual normalized moving frame. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary InnerProductSpace ContinuousLinearMap

theorem frame_inner_expand (p q : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) (x y : Space) :
    (∑ j : Fin 3, ⟪frame p q j,x⟫_ℝ * ⟪frame p q j,y⟫_ℝ) = ⟪x,y⟫_ℝ := by
  have hb := (frameBasis p q hp hq hpq).sum_inner_mul_inner x y
  simp only [frameBasis_apply] at hb
  calc
    (∑ j : Fin 3, ⟪frame p q j,x⟫_ℝ * ⟪frame p q j,y⟫_ℝ) =
        ∑ j : Fin 3, ⟪x,frame p q j⟫_ℝ * ⟪frame p q j,y⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm x (frame p q j)]
    _ = _ := hb

theorem movingRayRate_identity (B M : Space →L[ℝ] Space) (p q x : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) (i : Fin 3) :
    -⟪M (frame p q i),x⟫_ℝ + ⟪frameRate B p q i,x⟫_ℝ =
      -(∑ j : Fin 3, (frameMatrix M p q j i -
        EulerPacketRay.frameSkew (frameMatrix B p q) j i) * ⟪frame p q j,x⟫_ℝ) := by
  have hsk (j : Fin 3) : EulerPacketRay.frameSkew (frameMatrix B p q) j i =
      ⟪frame p q j,frameRate B p q i⟫_ℝ := (frameRate_skew B p q hp hq hpq j i).symm
  simp_rw [hsk, frameMatrix, sub_mul, Finset.sum_sub_distrib]
  rw [frame_inner_expand p q hp hq hpq, frame_inner_expand p q hp hq hpq]
  ring

def movingRay (m v r : ℝ → Space) (t : ℝ) (i : Fin 3) : ℝ :=
  ⟪normalizedFrame m v t i,r t⟫_ℝ

/-- The actual moving-coordinate ray obeys `-(M-S)ᵀ`, with the skew
matrix already derived from the older primary ODE. -/
theorem movingRay_hasDerivAt (B M : Space →L[ℝ] Space)
    {m v r : ℝ → Space} {t : ℝ}
    (hm : HasDerivAt m (-B.adjoint (m t)) t)
    (hv : HasDerivAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) t)
    (hr : HasDerivAt r (-M.adjoint (r t)) t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) (i : Fin 3) :
    HasDerivAt (fun s => movingRay m v r s i)
      (-(∑ j : Fin 3, (frameMatrix M (unit (m t)) (unit (v t)) j i -
        EulerPacketRay.frameSkew (frameMatrix B (unit (m t)) (unit (v t))) j i) *
          movingRay m v r t j)) t := by
  have h := (normalizedFrame_hasDerivAt B hm hv hm0 hv0 hmv i).inner ℝ hr
  have he := movingRayRate_identity B M (unit (m t)) (unit (v t)) (r t)
    (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv) i
  simpa only [movingRay, normalizedFrame, inner_neg_right, adjoint_inner_right, he] using h

/-- The same physical coordinate equation holds with one-sided endpoint derivatives. -/
theorem movingRay_hasDerivWithinAt (B M : Space →L[ℝ] Space)
    {m v r : ℝ → Space} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hr : HasDerivWithinAt r (-M.adjoint (r t)) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) (i : Fin 3) :
    HasDerivWithinAt (fun s => movingRay m v r s i)
      (-(∑ j : Fin 3, (frameMatrix M (unit (m t)) (unit (v t)) j i -
        EulerPacketRay.frameSkew (frameMatrix B (unit (m t)) (unit (v t))) j i) *
          movingRay m v r t j)) S t := by
  have h := (normalizedFrame_hasDerivWithinAt B hm hv hm0 hv0 hmv i).inner ℝ hr
  have he := movingRayRate_identity B M (unit (m t)) (unit (v t)) (r t)
    (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv) i
  simpa only [movingRay, normalizedFrame, inner_neg_right, adjoint_inner_right, he] using h

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketScaledRay.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! The actual ray in the source time and coordinate scaling. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace

def physicalTime (t₀ a ε τ : ℝ) : ℝ := t₀ + (ε/a)*τ

theorem physicalTime_hasDerivAt (t₀ a ε τ : ℝ) :
    HasDerivAt (physicalTime t₀ a ε) (ε/a) τ := by
  convert! ((hasDerivAt_id τ).const_mul (ε/a)).const_add t₀ using 1
  simp

theorem rayScale_ne_zero {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) : rayScale ε i ≠ 0 := by
  unfold rayScale
  split_ifs
  · exact hε
  · exact one_ne_zero

theorem scaledRayRate_algebra {a ε s₀ : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (M S : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ) (i : Fin 3) :
    ((-(∑ j : Fin 3, (M j i-S j i)*R j))*(ε/a))/(s₀*rayScale ε i) =
      ∑ j : Fin 3, scaledRayEntry a ε M S i j*(R j/(s₀*rayScale ε j)) := by
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  unfold scaledRayEntry
  field_simp [ha, hs₀, rayScale_ne_zero hε i, rayScale_ne_zero hε j]

def scaledRay (m v r : ℝ → Space) (s₀ t₀ a ε τ : ℝ) (i : Fin 3) : ℝ :=
  movingRay m v r (physicalTime t₀ a ε τ) i / (s₀*rayScale ε i)

/-- The physical ODE supplies exactly the scaled coefficient matrix whose
entrywise errors are controlled in the existing propagation proof. -/
theorem scaledRay_hasDerivAt (B M : Space →L[ℝ] Space)
    {m v r : ℝ → Space} {s₀ t₀ a ε τ : ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hm : HasDerivAt m (-B.adjoint (m (physicalTime t₀ a ε τ))) (physicalTime t₀ a ε τ))
    (hv : HasDerivAt v (-B (v (physicalTime t₀ a ε τ)) +
      (2*⟪m (physicalTime t₀ a ε τ),B (v (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖m (physicalTime t₀ a ε τ)‖^2) • m (physicalTime t₀ a ε τ)) (physicalTime t₀ a ε τ))
    (hr : HasDerivAt r (-M.adjoint (r (physicalTime t₀ a ε τ))) (physicalTime t₀ a ε τ))
    (hm0 : m (physicalTime t₀ a ε τ) ≠ 0) (hv0 : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) (i : Fin 3) :
    HasDerivAt (fun σ => scaledRay m v r s₀ t₀ a ε σ i)
      (∑ j : Fin 3, scaledRayEntry a ε
        (frameMatrix M (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))))
        (frameSkew (frameMatrix B (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))))
        i j * scaledRay m v r s₀ t₀ a ε τ j) τ := by
  have h := ((movingRay_hasDerivAt B M hm hv hr hm0 hv0 hmv i).comp τ
    (physicalTime_hasDerivAt t₀ a ε τ)).div_const (s₀*rayScale ε i)
  rw [scaledRayRate_algebra ha hε hs₀] at h
  simpa only [scaledRay, Function.comp_def] using h

/-- The same rescaling for actual one-sided time derivatives. -/
theorem scaledRay_hasDerivWithinAt (B M : Space →L[ℝ] Space)
    {m v r : ℝ → Space} {s₀ t₀ a ε τ : ℝ} {S U : Set ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hm : HasDerivWithinAt m (-B.adjoint (m (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hv : HasDerivWithinAt v (-B (v (physicalTime t₀ a ε τ)) +
      (2*⟪m (physicalTime t₀ a ε τ),B (v (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖m (physicalTime t₀ a ε τ)‖^2) • m (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hr : HasDerivWithinAt r (-M.adjoint (r (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hm0 : m (physicalTime t₀ a ε τ) ≠ 0) (hv0 : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0) (i : Fin 3) :
    HasDerivWithinAt (fun σ => scaledRay m v r s₀ t₀ a ε σ i)
      (∑ j : Fin 3, scaledRayEntry a ε
        (frameMatrix M (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ))))
        (frameSkew (frameMatrix B (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))))
        i j * scaledRay m v r s₀ t₀ a ε τ j) U τ := by
  have h := ((movingRay_hasDerivWithinAt B M hm hv hr hm0 hv0 hmv i).comp τ
    (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap).div_const (s₀*rayScale ε i)
  rw [scaledRayRate_algebra ha hε hs₀] at h
  simpa only [scaledRay, Function.comp_def] using h

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalCoefficients.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
Physical operator bounds and the actual homogeneous primary imply the
small scaled matrix errors used in source propagation.  The fixed numerical
loss absorbs rotation of the normalized frame.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketCoefficientControl InnerProductSpace ContinuousLinearMap

def rescaledFrame (B : ℝ → Space →L[ℝ] Space) (m v : ℝ → Space)
    (t₀ a ε τ : ℝ) : Fin 3 → Fin 3 → ℝ :=
  frameMatrix (B (physicalTime t₀ a ε τ))
    (unit (m (physicalTime t₀ a ε τ))) (unit (v (physicalTime t₀ a ε τ)))

def rescaledShear (c : ℝ) (m v : ℝ → Space) (t₀ a ε τ : ℝ) : ℝ :=
  primaryShear c m v (physicalTime t₀ a ε τ)

/-- All three coefficient-error bounds follow from physical norm and time
derivative bounds.  In particular, no frame-motion or scaled matrix bound
appears as a hypothesis. -/
theorem physical_matrix_errors
    {B B₁ M E : ℝ → Space →L[ℝ] Space} {m v : ℝ → Space}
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
    (hparent : ∀ t ∈ S, M t = B t+
      primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t))+E t)
    (hb0 : rescaledFrame B m v t₀ a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t₀ a ε 0 2 1 = a*β)
    (hh0 : rescaledShear c m v t₀ a ε 0 = a/ε^2) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    ε ≤ e ∧ ∀ τ ∈ Icc 0 Θ,
      (∀ i j, |scaledRayEntry a ε (rescaledFrame M m v t₀ a ε τ)
        (frameSkew (rescaledFrame B m v t₀ a ε τ)) i j-idealRayEntry β i j| ≤ 4*e) ∧
      (∀ i j, |scaledVelocityEntry a ε (rescaledFrame M m v t₀ a ε τ) i j-
        idealVelocityEntry β i j| ≤ 3*e) ∧
      (∀ j, |scaledVelocityEntry a ε (fun i j => rescaledFrame M m v t₀ a ε τ i j+
          frameSkew (rescaledFrame B m v t₀ a ε τ) i j) 0 j-idealUnprojectedEntry 0 j| ≤ 5*e ∧
        |scaledVelocityEntry a ε (fun i j => rescaledFrame M m v t₀ a ε τ i j+
          frameSkew (rescaledFrame B m v t₀ a ε τ) i j) 1 j-idealUnprojectedEntry 1 j| ≤ 5*e) := by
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
  refine ⟨herr.1, ?_⟩
  intro τ hτ
  have ht := hmap hτ
  have hparent' : rescaledFrame M m v t₀ a ε τ = parentEntry (Bf τ) (Ef τ) (Hf τ) := by
    dsimp [rescaledFrame, Bf, Ef, Hf, rescaledShear]
    rw [hparent _ ht]
    exact frameMatrix_parent _ _ _ _ _ (unit_inner_self (hm0 _ ht))
      (unit_inner_self (hv0 _ ht)) (unit_inner_zero (hmv _ ht))
  rw [hparent']
  exact raw_frame_matrix_errors (ne_of_gt ha0) hε herr.1 (by positivity)
    hsmall (herr.2 τ hτ).1 (herr.2 τ hτ).2.1 (herr.2 τ hτ).2.2.1
      (herr.2 τ hτ).2.2.2.1 (herr.2 τ hτ).2.2.2.2

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketMatrixContinuity.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Continuity of the actual rescaled moving-frame matrices. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace

theorem rescaledFrame_continuousOn (B D : ℝ → Space →L[ℝ] Space)
    {m v : ℝ → Space} {S U : Set ℝ} {t₀ a ε : ℝ}
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hDc : ContinuousOn D S)
    (hm : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hv : ∀ t ∈ S, HasDerivWithinAt v (-(B t) (v t)+
      (2*⟪m t,(B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t,v t⟫_ℝ = 0) :
    ∀ i j, ContinuousOn (fun τ => rescaledFrame D m v t₀ a ε τ i j) U := by
  have ht : ContinuousOn (physicalTime t₀ a ε) U := by unfold physicalTime; fun_prop
  have hf : ∀ i, ContinuousOn (fun t => normalizedFrame m v t i) S := by
    intro i t hts
    exact (normalizedFrame_hasDerivWithinAt (B t) (hm t hts) (hv t hts)
      (hm0 t hts) (hv0 t hts) (hmv t hts) i).continuousWithinAt
  intro i j
  exact ((hf i).comp ht hmap).inner ((hDc.comp ht hmap).clm_apply ((hf j).comp ht hmap))

theorem frameSkew_continuousOn {B : ℝ → Fin 3 → Fin 3 → ℝ} {U : Set ℝ}
    (hB : ∀ i j, ContinuousOn (fun τ => B τ i j) U) :
    ∀ i j, ContinuousOn (fun τ => frameSkew (B τ) i j) U := by
  intro i j
  unfold frameSkew
  split_ifs <;> fun_prop

theorem scaledRayEntry_continuousOn {M S : ℝ → Fin 3 → Fin 3 → ℝ} {U : Set ℝ}
    (a ε : ℝ) (hM : ∀ i j, ContinuousOn (fun τ => M τ i j) U)
    (hS : ∀ i j, ContinuousOn (fun τ => S τ i j) U) :
    ∀ i j, ContinuousOn (fun τ => scaledRayEntry a ε (M τ) (S τ) i j) U := by
  intro i j
  unfold scaledRayEntry
  fun_prop

theorem scaledVelocityEntry_continuousOn {M : ℝ → Fin 3 → Fin 3 → ℝ} {U : Set ℝ}
    (a ε : ℝ) (hM : ∀ i j, ContinuousOn (fun τ => M τ i j) U) :
    ∀ i j, ContinuousOn (fun τ => scaledVelocityEntry a ε (M τ) i j) U := by
  intro i j
  unfold scaledVelocityEntry
  fun_prop

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketMovingVelocity.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! The actual projected primary-velocity ODE in the normalized moving frame. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace ContinuousLinearMap

theorem frameSkew_antisymm (B : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    frameSkew B j i = -frameSkew B i j := by
  fin_cases i <;> fin_cases j <;> simp [frameSkew, Fin.ext_iff]

theorem frameMatrix_adjoint (B : Space →L[ℝ] Space) (p q : Space) (i j : Fin 3) :
    frameMatrix B.adjoint p q i j = frameMatrix B p q j i := by
  unfold frameMatrix
  rw [adjoint_inner_right, real_inner_comm (frame p q j) (B (frame p q i))]

theorem frame_action (M : Space →L[ℝ] Space) (p q x : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) (i : Fin 3) :
    (∑ j : Fin 3, frameMatrix M p q i j * ⟪frame p q j,x⟫_ℝ) =
      ⟪frame p q i,M x⟫_ℝ := by
  have h := frame_inner_expand p q hp hq hpq (M.adjoint (frame p q i)) x
  have hm (j : Fin 3) : ⟪frame p q j,M.adjoint (frame p q i)⟫_ℝ = frameMatrix M p q i j := by
    rw [adjoint_inner_right, real_inner_comm (frame p q i) (M (frame p q j))]
    rfl
  simp only [hm, adjoint_inner_left] at h
  exact h

theorem frame_norm_sq (p q x : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    (∑ j : Fin 3, ⟪frame p q j,x⟫_ℝ^2) = ‖x‖^2 := by
  simpa only [pow_two, real_inner_self_eq_norm_sq] using frame_inner_expand p q hp hq hpq x x

theorem frame_flux (M : Space →L[ℝ] Space) (p q r w : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) :
    (∑ i : Fin 3, ⟪frame p q i,r⟫_ℝ *
      (∑ j : Fin 3, frameMatrix M p q i j * ⟪frame p q j,w⟫_ℝ)) = ⟪r,M w⟫_ℝ := by
  simp_rw [frame_action M p q w hp hq hpq]
  exact frame_inner_expand p q hp hq hpq r (M w)

theorem movingVelocityRate_identity (B M : Space →L[ℝ] Space) (p q w : Space)
    (hp : ⟪p,p⟫_ℝ = 1) (hq : ⟪q,q⟫_ℝ = 1) (hpq : ⟪p,q⟫_ℝ = 0) (i : Fin 3) :
    -⟪frame p q i,M w⟫_ℝ + ⟪frameRate B p q i,w⟫_ℝ =
      -(∑ j : Fin 3, (frameMatrix M p q i j + frameSkew (frameMatrix B p q) i j) *
        ⟪frame p q j,w⟫_ℝ) := by
  have h := movingRayRate_identity B M.adjoint p q w hp hq hpq i
  rw [adjoint_inner_left] at h
  simpa only [frameMatrix_adjoint, frameSkew_antisymm (frameMatrix B p q) i,
    sub_neg_eq_add] using h

def movingVelocity (m v w : ℝ → Space) (t : ℝ) (i : Fin 3) : ℝ :=
  ⟪normalizedFrame m v t i,w t⟫_ℝ

def movingFlux (M : Space →L[ℝ] Space) (m v r w : ℝ → Space) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, movingRay m v r t i *
    (∑ j : Fin 3, frameMatrix M (unit (m t)) (unit (v t)) i j * movingVelocity m v w t j)

def movingDenominator (m v r : ℝ → Space) (t : ℝ) : ℝ :=
  ∑ j : Fin 3, (movingRay m v r t j)^2

theorem movingFlux_eq (M : Space →L[ℝ] Space) (m v r w : ℝ → Space) (t : ℝ)
    (hm : m t ≠ 0) (hv : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) :
    movingFlux M m v r w t = ⟪r t,M (w t)⟫_ℝ :=
  frame_flux M (unit (m t)) (unit (v t)) (r t) (w t)
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)

theorem movingDenominator_eq (m v r : ℝ → Space) (t : ℝ)
    (hm : m t ≠ 0) (hv : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) :
    movingDenominator m v r t = ‖r t‖^2 :=
  frame_norm_sq (unit (m t)) (unit (v t)) (r t)
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv)

theorem moving_pairing (m v r w : ℝ → Space) (t : ℝ)
    (hm : m t ≠ 0) (hv : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) :
    (∑ j : Fin 3, movingRay m v r t j * movingVelocity m v w t j) = ⟪r t,w t⟫_ℝ :=
  frame_inner_expand (unit (m t)) (unit (v t))
    (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) (r t) (w t)

/-- The physical projected ODE becomes the exact `-(M+S)` moving-frame
equation, with its actual scalar pressure flux and denominator. -/
theorem movingVelocity_hasDerivWithinAt (B M : Space →L[ℝ] Space)
    {m v r w : ℝ → Space} {t : ℝ} {S : Set ℝ}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : HasDerivWithinAt v (-B (v t) + (2*⟪m t,B (v t)⟫_ℝ / ‖m t‖^2) • m t) S t)
    (hw : HasDerivWithinAt w (-M (w t) + (2*⟪r t,M (w t)⟫_ℝ / ‖r t‖^2) • r t) S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫_ℝ = 0) (i : Fin 3) :
    HasDerivWithinAt (fun s => movingVelocity m v w s i)
      (-(∑ j : Fin 3, (frameMatrix M (unit (m t)) (unit (v t)) i j +
        frameSkew (frameMatrix B (unit (m t)) (unit (v t))) i j) * movingVelocity m v w t j) +
        (2*movingFlux M m v r w t / movingDenominator m v r t)*movingRay m v r t i) S t := by
  have h := (normalizedFrame_hasDerivWithinAt B hm hv hm0 hv0 hmv i).inner ℝ hw
  apply h.congr_deriv
  rw [movingFlux_eq M m v r w t hm0 hv0 hmv, movingDenominator_eq m v r t hm0 hv0 hmv]
  have he := movingVelocityRate_identity B M (unit (m t)) (unit (v t)) (w t)
    (unit_inner_self hm0) (unit_inner_self hv0) (unit_inner_zero hmv) i
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right]
  change -⟪frame (unit (m t)) (unit (v t)) i,M (w t)⟫_ℝ +
    (2*⟪r t,M (w t)⟫_ℝ/‖r t‖^2)*movingRay m v r t i +
      ⟪frameRate B (unit (m t)) (unit (v t)) i,w t⟫_ℝ = _
  simp only [movingVelocity, normalizedFrame]
  linarith only [he]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketScaledVelocityAlgebra.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Exact finite-dimensional algebra of the source ray/velocity scaling. -/

noncomputable section


namespace EulerPacketMovingFrame

open EulerPacketRay

def velocityScale (ε : ℝ) (i : Fin 3) : ℝ := if i = 1 then 1 else ε

theorem velocityScale_ne_zero {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) : velocityScale ε i ≠ 0 := by
  unfold velocityScale
  split_ifs
  · exact one_ne_zero
  · exact hε

theorem scaling_denominator (s₀ ε : ℝ) (R : Fin 3 → ℝ) :
    (∑ j : Fin 3, (s₀*rayScale ε j*R j)^2) =
      s₀^2 * rayDenominator ε (R 0) (R 1) (R 2) := by
  norm_num [Fin.sum_univ_three, rayScale, rayDenominator, Fin.ext_iff]
  ring

theorem scaling_flux {a : ℝ} (ha : a ≠ 0) (s₀ ε : ℝ)
    (M : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) :
    (∑ i : Fin 3, (s₀*rayScale ε i*R i) *
      (∑ j : Fin 3, M i j*(velocityScale ε j*V j))) =
      s₀*a*velocityNumerator (scaledVelocityEntry a ε M)
        (R 0) (R 1) (R 2) (V 0) (V 1) (V 2) := by
  norm_num [Fin.sum_univ_three, rayScale, velocityScale, scaledVelocityEntry,
    velocityNumerator, Fin.ext_iff]
  field_simp

theorem scaling_pairing (s₀ ε : ℝ) (R V : Fin 3 → ℝ) :
    (∑ i : Fin 3, (s₀*rayScale ε i*R i)*(velocityScale ε i*V i)) =
      s₀*ε*(R 0*V 0+R 1*V 1+R 2*V 2) := by
  norm_num [Fin.sum_univ_three, rayScale, velocityScale, Fin.ext_iff]
  ring

theorem scaling_velocity_rate {a ε s₀ D : ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0) (hD : D ≠ 0)
    (M S : Fin 3 → Fin 3 → ℝ) (R V : Fin 3 → ℝ) (J : ℝ) (i : Fin 3) :
    ((-(∑ j : Fin 3, (M i j+S i j)*(velocityScale ε j*V j)) +
      (2*(s₀*a*J)/(s₀^2*D))*(s₀*rayScale ε i*R i))*(ε/a))/velocityScale ε i =
      -(∑ j : Fin 3, scaledVelocityEntry a ε (fun i j => M i j+S i j) i j * V j) +
        2*(rayScale ε i)^2*R i*J/D := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_three, velocityScale, rayScale, scaledVelocityEntry, Fin.ext_iff] <;>
    field_simp

def scaledVelocityRhs (A C : Fin 3 → Fin 3 → ℝ) (ε : ℝ) (R V : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  -(∑ j : Fin 3, C i j*V j) + 2*(rayScale ε i)^2*R i *
    velocityNumerator A (R 0) (R 1) (R 2) (V 0) (V 1) (V 2) /
      rayDenominator ε (R 0) (R 1) (R 2)

theorem thirdVelocity_of_pairing (R V : Fin 3 → ℝ) (hN : R 2 ≠ 0)
    (hRV : R 0*V 0+R 1*V 1+R 2*V 2 = 0) :
    V 2 = velocityThird (R 0) (R 1) (R 2) (V 0) (V 1) := by
  unfold velocityThird
  apply (eq_div_iff hN).2
  linarith only [hRV]

theorem scaledVelocityRhs_first (A C : Fin 3 → Fin 3 → ℝ) (ε : ℝ) (R V : Fin 3 → ℝ)
    (hV : V 2 = velocityThird (R 0) (R 1) (R 2) (V 0) (V 1)) :
    scaledVelocityRhs A C ε R V 0 = velocityFirstRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1) := by
  norm_num [scaledVelocityRhs, velocityFirstRhs, rayScale, Fin.sum_univ_three, Fin.ext_iff, hV]

theorem scaledVelocityRhs_second (A C : Fin 3 → Fin 3 → ℝ) (ε : ℝ) (R V : Fin 3 → ℝ)
    (hV : V 2 = velocityThird (R 0) (R 1) (R 2) (V 0) (V 1)) :
    scaledVelocityRhs A C ε R V 1 = velocitySecondRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1) := by
  norm_num [scaledVelocityRhs, velocitySecondRhs, rayScale, Fin.sum_univ_three, Fin.ext_iff, hV]

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketScaledVelocity.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The actual projected velocity equation after the source scaling, with its
pressure numerator and denominator identified exactly.  The first two rows
therefore feed the existing scalar-amplification estimates.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay InnerProductSpace

def scaledVelocity (m v w : ℝ → Space) (t₀ a ε τ : ℝ) (i : Fin 3) : ℝ :=
  movingVelocity m v w (physicalTime t₀ a ε τ) i / velocityScale ε i

theorem scaledRay_restore (m v r : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0) (i : Fin 3) :
    s₀*rayScale ε i*scaledRay m v r s₀ t₀ a ε τ i = movingRay m v r (physicalTime t₀ a ε τ) i := by
  unfold scaledRay
  field_simp [hs₀, rayScale_ne_zero hε i]

theorem scaledVelocity_restore (m v w : ℝ → Space) {t₀ a ε τ : ℝ}
    (hε : ε ≠ 0) (i : Fin 3) :
    velocityScale ε i*scaledVelocity m v w t₀ a ε τ i = movingVelocity m v w (physicalTime t₀ a ε τ) i := by
  unfold scaledVelocity
  field_simp [velocityScale_ne_zero hε i]

def scaledAction (M : Space →L[ℝ] Space) (m v : ℝ → Space) (a ε t : ℝ) : Fin 3 → Fin 3 → ℝ :=
  scaledVelocityEntry a ε (frameMatrix M (unit (m t)) (unit (v t)))

def scaledTransport (B M : Space →L[ℝ] Space) (m v : ℝ → Space) (a ε t : ℝ) : Fin 3 → Fin 3 → ℝ :=
  scaledVelocityEntry a ε (fun i j => frameMatrix M (unit (m t)) (unit (v t)) i j +
    frameSkew (frameMatrix B (unit (m t)) (unit (v t))) i j)

theorem movingDenominator_scaling (m v r : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0) :
    movingDenominator m v r (physicalTime t₀ a ε τ) = s₀^2 *
      rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
        (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2) := by
  unfold movingDenominator
  simp_rw [← scaledRay_restore m v r hs₀ hε]
  exact scaling_denominator s₀ ε (scaledRay m v r s₀ t₀ a ε τ)

theorem movingFlux_scaling (M : Space →L[ℝ] Space) (m v r w : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (ha : a ≠ 0) (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0) :
    movingFlux M m v r w (physicalTime t₀ a ε τ) = s₀*a*
      velocityNumerator (scaledAction M m v a ε (physicalTime t₀ a ε τ))
        (scaledRay m v r s₀ t₀ a ε τ 0) (scaledRay m v r s₀ t₀ a ε τ 1)
        (scaledRay m v r s₀ t₀ a ε τ 2)
        (scaledVelocity m v w t₀ a ε τ 0) (scaledVelocity m v w t₀ a ε τ 1)
        (scaledVelocity m v w t₀ a ε τ 2) := by
  unfold movingFlux
  simp_rw [← scaledRay_restore m v r hs₀ hε, ← scaledVelocity_restore m v w hε]
  exact scaling_flux ha s₀ ε _ _ _

theorem scaled_pairing_zero (m v r w : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0) :
    scaledRay m v r s₀ t₀ a ε τ 0*scaledVelocity m v w t₀ a ε τ 0 +
      scaledRay m v r s₀ t₀ a ε τ 1*scaledVelocity m v w t₀ a ε τ 1 +
      scaledRay m v r s₀ t₀ a ε τ 2*scaledVelocity m v w t₀ a ε τ 2 = 0 := by
  have h := moving_pairing m v r w (physicalTime t₀ a ε τ) hm hv hmv
  rw [hrw] at h
  simp_rw [← scaledRay_restore m v r hs₀ hε, ← scaledVelocity_restore m v w hε] at h
  rw [scaling_pairing] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hs₀ hε)

theorem scaled_denominator_ne_zero (m v r : ℝ → Space) {s₀ t₀ a ε τ : ℝ}
    (hs₀ : s₀ ≠ 0) (hε : ε ≠ 0)
    (hm : m (physicalTime t₀ a ε τ) ≠ 0) (hv : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hr : r (physicalTime t₀ a ε τ) ≠ 0) :
    rayDenominator ε (scaledRay m v r s₀ t₀ a ε τ 0)
      (scaledRay m v r s₀ t₀ a ε τ 1) (scaledRay m v r s₀ t₀ a ε τ 2) ≠ 0 := by
  have h := movingDenominator_scaling m v r hs₀ hε (t₀ := t₀) (a := a) (τ := τ)
  rw [movingDenominator_eq m v r _ hm hv hmv] at h
  intro hz
  rw [hz, mul_zero] at h
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hr) h

/-- The actual three scaled velocity coordinates satisfy the exact projected
system, including the small middle-row pressure factor `ε²`. -/
theorem scaledVelocity_hasDerivWithinAt (B M : Space →L[ℝ] Space)
    {m v r w : ℝ → Space} {s₀ t₀ a ε τ : ℝ} {S U : Set ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hm : HasDerivWithinAt m (-B.adjoint (m (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hv : HasDerivWithinAt v (-B (v (physicalTime t₀ a ε τ)) +
      (2*⟪m (physicalTime t₀ a ε τ),B (v (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖m (physicalTime t₀ a ε τ)‖^2) • m (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hw : HasDerivWithinAt w (-M (w (physicalTime t₀ a ε τ)) +
      (2*⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖r (physicalTime t₀ a ε τ)‖^2) • r (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hm0 : m (physicalTime t₀ a ε τ) ≠ 0) (hv0 : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hr0 : r (physicalTime t₀ a ε τ) ≠ 0) (i : Fin 3) :
    HasDerivWithinAt (fun σ => scaledVelocity m v w t₀ a ε σ i)
      (scaledVelocityRhs (scaledAction M m v a ε (physicalTime t₀ a ε τ))
        (scaledTransport B M m v a ε (physicalTime t₀ a ε τ)) ε
        (scaledRay m v r s₀ t₀ a ε τ) (scaledVelocity m v w t₀ a ε τ) i) U τ := by
  have h := ((movingVelocity_hasDerivWithinAt B M hm hv hw hm0 hv0 hmv i).comp τ
    (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap).div_const (velocityScale ε i)
  rw [movingFlux_scaling M m v r w ha hs₀ hε, movingDenominator_scaling m v r hs₀ hε] at h
  simp_rw [← scaledVelocity_restore m v w hε, ← scaledRay_restore m v r hs₀ hε] at h
  rw [scaling_velocity_rate ha hε hs₀ (scaled_denominator_ne_zero m v r hs₀ hε hm0 hv0 hmv hr0)] at h
  simpa only [scaledVelocityRhs, scaledTransport, scaledAction, scaledVelocity, Function.comp_def] using h

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketScaledVelocitySystem.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The actual scaled velocity supplies the first two equations and the scalar
flux equation used in amplification.  Only the first two transport rows are
relevant; the auxiliary third row in the scalar estimate is filled explicitly.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketBridge InnerProductSpace

/-- A harmless third-row extension of a two-row transport matrix. -/
def firstTwoRows (C : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  if i = 0 then C 0 j else C 1 j

theorem velocityFirstRhs_firstTwoRows (A C : Fin 3 → Fin 3 → ℝ)
    (ε P Q N U V : ℝ) :
    velocityFirstRhs A (firstTwoRows C) ε P Q N U V =
      velocityFirstRhs A C ε P Q N U V := by
  simp [velocityFirstRhs, firstTwoRows]

theorem velocitySecondRhs_firstTwoRows (A C : Fin 3 → Fin 3 → ℝ)
    (ε P Q N U V : ℝ) :
    velocitySecondRhs A (firstTwoRows C) ε P Q N U V =
      velocitySecondRhs A C ε P Q N U V := by
  simp [velocitySecondRhs, firstTwoRows]

/-- The scalar error estimate needs no assumption on the physical third
transport row. -/
theorem velocity_rhs_error_firstTwo
    {A C : Fin 3 → Fin 3 → ℝ} {Θ e ε β P Q N P₀ Q₀ U V : ℝ}
    (hΘ : 1 ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hsmall : 10000 * e * Θ ^ 5 ≤ 1) (hβ : |β| ≤ 1)
    (hA : ∀ i j, |A i j - idealVelocityEntry β i j| ≤ 3 * e)
    (hC : ∀ j, |C 0 j - idealUnprojectedEntry 0 j| ≤ 5 * e ∧
      |C 1 j - idealUnprojectedEntry 1 j| ≤ 5 * e)
    (hP₀ : |P₀| ≤ Θ ^ 2) (hQ₀ : |Q₀| ≤ 2 * Θ ^ 2)
    (hP : |P - P₀| ≤ 800 * e * Θ ^ 5)
    (hQ : |Q - Q₀| ≤ 800 * e * Θ ^ 5)
    (hN : |N - 1| ≤ 800 * e * Θ ^ 5) :
    |velocityFirstRhs A C ε P Q N U V -
        (-2 * V + 2 * P₀ * ((P₀ + β) * V + Q₀ * U) / (1 + P₀ ^ 2))| +
      |velocitySecondRhs A C ε P Q N U V + U| ≤
        200000 * e * Θ ^ 12 * (|U| + |V|) := by
  have hC' : ∀ i j, |firstTwoRows C i j - idealUnprojectedEntry i j| ≤ 5 * e := by
    intro i j
    fin_cases i
    · simpa [firstTwoRows] using (hC j).1
    · simpa [firstTwoRows] using (hC j).2
    · simpa [firstTwoRows, idealUnprojectedEntry] using (hC j).2
  simpa only [velocityFirstRhs_firstTwoRows, velocitySecondRhs_firstTwoRows] using
    velocity_rhs_error hΘ he hε hεe hsmall hβ hA hC' hP₀ hQ₀ hP hQ hN

/-- The actual tangency constraint removes the third scaled coordinate. -/
theorem scaledVelocity_firstTwo_hasDerivWithinAt (B M : Space →L[ℝ] Space)
    {m v r w : ℝ → Space} {s₀ t₀ a ε τ : ℝ} {S U : Set ℝ}
    (ha : a ≠ 0) (hε : ε ≠ 0) (hs₀ : s₀ ≠ 0)
    (hmap : MapsTo (physicalTime t₀ a ε) U S)
    (hm : HasDerivWithinAt m (-B.adjoint (m (physicalTime t₀ a ε τ))) S (physicalTime t₀ a ε τ))
    (hv : HasDerivWithinAt v (-B (v (physicalTime t₀ a ε τ)) +
      (2*⟪m (physicalTime t₀ a ε τ),B (v (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖m (physicalTime t₀ a ε τ)‖^2) • m (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hw : HasDerivWithinAt w (-M (w (physicalTime t₀ a ε τ)) +
      (2*⟪r (physicalTime t₀ a ε τ),M (w (physicalTime t₀ a ε τ))⟫_ℝ /
        ‖r (physicalTime t₀ a ε τ)‖^2) • r (physicalTime t₀ a ε τ)) S (physicalTime t₀ a ε τ))
    (hm0 : m (physicalTime t₀ a ε τ) ≠ 0) (hv0 : v (physicalTime t₀ a ε τ) ≠ 0)
    (hmv : ⟪m (physicalTime t₀ a ε τ),v (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hr0 : r (physicalTime t₀ a ε τ) ≠ 0)
    (hrw : ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0)
    (hN : scaledRay m v r s₀ t₀ a ε τ 2 ≠ 0) :
    let R := scaledRay m v r s₀ t₀ a ε τ
    let V := scaledVelocity m v w t₀ a ε τ
    let A := scaledAction M m v a ε (physicalTime t₀ a ε τ)
    let C := scaledTransport B M m v a ε (physicalTime t₀ a ε τ)
    HasDerivWithinAt (fun σ => scaledVelocity m v w t₀ a ε σ 0)
      (velocityFirstRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1)) U τ ∧
    HasDerivWithinAt (fun σ => scaledVelocity m v w t₀ a ε σ 1)
      (velocitySecondRhs A C ε (R 0) (R 1) (R 2) (V 0) (V 1)) U τ := by
  have hthird := thirdVelocity_of_pairing _ _ hN
    (scaled_pairing_zero m v r w hs₀ hε hm0 hv0 hmv hrw)
  constructor
  · have h := scaledVelocity_hasDerivWithinAt B M ha hε hs₀ hmap hm hv hw hm0 hv0 hmv hr0 0
    rw [scaledVelocityRhs_first _ _ _ _ _ hthird] at h
    exact h
  · have h := scaledVelocity_hasDerivWithinAt B M ha hε hs₀ hmap hm hv hw hm0 hv0 hmv hr0 1
    rw [scaledVelocityRhs_second _ _ _ _ _ hthird] at h
    exact h

/-- The flux identity is valid with the actual one-sided endpoint derivatives
of packet paths, as well as in the interior. -/
theorem velocity_scalar_flux_within
    {β t u₁ v₁ : ℝ} {U V : ℝ → ℝ} {S : Set ℝ}
    (hU : HasDerivWithinAt U u₁ S t) (hV : HasDerivWithinAt V v₁ S t) :
    HasDerivWithinAt V (-U t + (v₁ + U t)) S t ∧
    HasDerivWithinAt (fun s => (1 + (β * s ^ 2) ^ 2) * (-U s))
      (2 * (1 - β * (β * t ^ 2)) * V t + (1 + (β * t ^ 2) ^ 2) *
        (-u₁ + idealVelocityFirst β t (U t) (V t))) S t := by
  refine ⟨hV.congr_deriv (by ring), ?_⟩
  have hD : HasDerivAt (fun s : ℝ => 1 + (β * s ^ 2) ^ 2) (4 * β ^ 2 * t ^ 3) t := by
    convert! ((((hasDerivAt_id t).pow 2).const_mul β).pow 2).const_add 1 using 1
    simp only [Pi.pow_apply, id_eq]
    ring
  apply (hD.hasDerivWithinAt.mul hU.neg).congr_deriv
  have hden : 1 + (β * t ^ 2) ^ 2 ≠ 0 := by positivity
  dsimp [idealVelocityFirst]
  field_simp
  ring

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketWithinStage.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The actual closed-interval packet equations feed the checked scalar
amplification theorem.  Endpoint derivatives are extended explicitly; only
the first two physical transport rows enter the comparison.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketStage EulerPacketPerturbation
  EulerClosedIntervalDerivativeExtension

/-- Relative amplification for paths with their genuine within-interval
equations.  The ideal reference solutions are constructed by the scalar ODE
existence theorem, not supplied as extra assumptions. -/
theorem controlled_stage_references_within
    {σ Θ T e ε lam : ℝ} {U V P Q N : ℝ → ℝ} {R A C : ℝ → Fin 3 → Fin 3 → ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hΘ : 1 ≤ Θ)
    (hT0 : 0 < T) (hT : T ≤ Θ) (he : 0 ≤ e) (hε : 0 ≤ ε) (hεe : ε ≤ e)
    (hlam : 0 ≤ lam) (hsmall : 1000000 * stabilityConstant * e * Θ ^ 40 ≤ 1)
    (hRc : ∀ i j, ContinuousOn (fun t => R t i j) (Icc 0 T))
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hCc : ∀ i j, ContinuousOn (fun t => C t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (R t 0 0 * P t + R t 0 1 * Q t + R t 0 2 * N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (R t 1 0 * P t + R t 1 1 * Q t + R t 1 2 * N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (R t 2 0 * P t + R t 2 1 * Q t + R t 2 2 * N t) (Icc 0 T) t)
    (hU : ∀ t ∈ Icc 0 T, HasDerivWithinAt U
      (velocityFirstRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt V
      (velocitySecondRhs (A t) (C t) ε (P t) (Q t) (N t) (U t) (V t)) (Icc 0 T) t)
    (hRclose : ∀ t ∈ Icc 0 T, ∀ i j, |R t i j - idealRayEntry (σ ^ 2) i j| ≤ 4 * e)
    (hAclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j - idealVelocityEntry (σ ^ 2) i j| ≤ 3 * e)
    (hCclose : ∀ t ∈ Icc 0 T, ∀ j,
      |C t 0 j - idealUnprojectedEntry 0 j| ≤ 5 * e ∧
      |C t 1 j - idealUnprojectedEntry 1 j| ≤ 5 * e)
    (hrayInitial : norm3 (P 0) (Q 0) (N 0 - 1) ≤ e)
    (hU0 : U 0 = -lam) (hV0 : V 0 = 1) :
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * F₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t) ∧
      (∀ t ∈ Icc 0 T, |V t - Z t| + |U t + Z₁ t| ≤
        160000000 * e * Θ ^ 29 * (1 + lam) * F t) ∧
      (∀ t ∈ Icc 1 T, 0 < V t ∧
        |V t / Z t - 1| ≤ stabilityConstant * e * Θ ^ 29 ∧
        |U t / V t + Z₁ t / Z t| ≤ 10 * (stabilityConstant * e * Θ ^ 29)) := by
  obtain ⟨P', hPeq, hP'⟩ := exists_extension hT0 hP
  obtain ⟨Q', hQeq, hQ'⟩ := exists_extension hT0 hQ
  obtain ⟨N', hNeq, hN'⟩ := exists_extension hT0 hN
  obtain ⟨U', hUeq, hU'⟩ := exists_extension hT0 hU
  obtain ⟨V', hVeq, hV'⟩ := exists_extension hT0 hV
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have hC'c : ∀ i j, ContinuousOn (fun t => firstTwoRows (C t) i j) (Icc 0 T) := by
    intro i j
    by_cases hi : i = 0
    · simpa only [firstTwoRows, hi, ite_true] using hCc 0 j
    · simpa only [firstTwoRows, hi, ite_false] using hCc 1 j
  have hC'close : ∀ t ∈ Icc 0 T, ∀ i j,
      |firstTwoRows (C t) i j - idealUnprojectedEntry i j| ≤ 5*e := by
    intro t ht i j
    fin_cases i
    · simpa [firstTwoRows] using (hCclose t ht j).1
    · simpa [firstTwoRows] using (hCclose t ht j).2
    · simpa [firstTwoRows, idealUnprojectedEntry] using (hCclose t ht j).2
  have hPe : ∀ t ∈ Icc 0 T, HasDerivAt P'
      (R t 0 0*P' t+R t 0 1*Q' t+R t 0 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hP' t ht
  have hQe : ∀ t ∈ Icc 0 T, HasDerivAt Q'
      (R t 1 0*P' t+R t 1 1*Q' t+R t 1 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hQ' t ht
  have hNe : ∀ t ∈ Icc 0 T, HasDerivAt N'
      (R t 2 0*P' t+R t 2 1*Q' t+R t 2 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hN' t ht
  have hUe : ∀ t ∈ Icc 0 T, HasDerivAt U'
      (velocityFirstRhs (A t) (firstTwoRows (C t)) ε (P' t) (Q' t) (N' t) (U' t) (V' t)) t := by
    intro t ht
    simpa only [velocityFirstRhs_firstTwoRows, hPeq ht, hQeq ht, hNeq ht, hUeq ht, hVeq ht] using hU' t ht
  have hVe : ∀ t ∈ Icc 0 T, HasDerivAt V'
      (velocitySecondRhs (A t) (firstTwoRows (C t)) ε (P' t) (Q' t) (N' t) (U' t) (V' t)) t := by
    intro t ht
    simpa only [velocitySecondRhs_firstTwoRows, hPeq ht, hQeq ht, hNeq ht, hUeq ht, hVeq ht] using hV' t ht
  have hri : norm3 (P' 0) (Q' 0) (N' 0-1) ≤ e := by
    simpa only [hPeq h0, hQeq h0, hNeq h0] using hrayInitial
  have hui : U' 0 = -lam := (hUeq h0).trans hU0
  have hvi : V' 0 = 1 := (hVeq h0).trans hV0
  obtain ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfF, hfZ, herr, hrel⟩ :=
    controlled_stage_references hσ hσsmall hΘ hT0.le hT he hε hεe hlam hsmall
      hRc hAc hC'c hPe hQe hNe hUe hVe hRclose hAclose hC'close hri hui hvi
  refine ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfF, hfZ, ?_, ?_⟩
  · intro t ht
    simpa only [hUeq ht, hVeq ht] using herr t ht
  · intro t ht
    have ht' : t ∈ Icc 0 T := ⟨le_trans (by norm_num) ht.1, ht.2⟩
    simpa only [hUeq ht', hVeq ht'] using hrel t ht

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketWithinRay.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Ray control for the genuine within-interval packet equations. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerPacketRay EulerPacketPerturbation EulerClosedIntervalDerivativeExtension

theorem ray_closeness_within
    {β Θ T e : ℝ} {A : ℝ → Fin 3 → Fin 3 → ℝ} {P Q N : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβupper : β ≤ 1) (hΘ : 1 ≤ Θ) (hT0 : 0 < T) (hT : T ≤ Θ)
    (he : 0 ≤ e) (hsmall : 400*e*Θ^5 ≤ 1)
    (hAc : ∀ i j, ContinuousOn (fun t => A t i j) (Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P
      (A t 0 0*P t+A t 0 1*Q t+A t 0 2*N t) (Icc 0 T) t)
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q
      (A t 1 0*P t+A t 1 1*Q t+A t 1 2*N t) (Icc 0 T) t)
    (hN : ∀ t ∈ Icc 0 T, HasDerivWithinAt N
      (A t 2 0*P t+A t 2 1*Q t+A t 2 2*N t) (Icc 0 T) t)
    (hclose : ∀ t ∈ Icc 0 T, ∀ i j, |A t i j-idealRayEntry β i j| ≤ e)
    (hinitial : norm3 (P 0) (Q 0) (N 0-1) ≤ e) :
    ∀ t ∈ Icc 0 T,
      norm3 (P t-β*t^2) (Q t+2*β*t) (N t-1) ≤ 200*e*Θ^5 ∧ 1/2 ≤ N t := by
  obtain ⟨P', hPeq, hP'⟩ := exists_extension hT0 hP
  obtain ⟨Q', hQeq, hQ'⟩ := exists_extension hT0 hQ
  obtain ⟨N', hNeq, hN'⟩ := exists_extension hT0 hN
  have hPe : ∀ t ∈ Icc 0 T, HasDerivAt P'
      (A t 0 0*P' t+A t 0 1*Q' t+A t 0 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hP' t ht
  have hQe : ∀ t ∈ Icc 0 T, HasDerivAt Q'
      (A t 1 0*P' t+A t 1 1*Q' t+A t 1 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hQ' t ht
  have hNe : ∀ t ∈ Icc 0 T, HasDerivAt N'
      (A t 2 0*P' t+A t 2 1*Q' t+A t 2 2*N' t) t := by
    intro t ht
    simpa only [hPeq ht, hQeq ht, hNeq ht] using hN' t ht
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have hi : norm3 (P' 0) (Q' 0) (N' 0-1) ≤ e := by
    simpa only [hPeq h0, hQeq h0, hNeq h0] using hinitial
  have h := ray_closeness_of_coefficient_error hβ hβupper hΘ hT0.le hT he hsmall
    hAc hPe hQe hNe hclose hi
  intro t ht
  simpa only [hPeq ht, hQeq ht, hNeq ht] using h t ht

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketTangentInvariant.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-! Tangency is preserved by the actual ray and projected velocity ODEs. -/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit InnerProductSpace ContinuousLinearMap

theorem tangentPairing_hasDerivWithinAt (M : Space →L[ℝ] Space)
    {r w : ℝ → Space} {t : ℝ} {S : Set ℝ}
    (hr : HasDerivWithinAt r (-M.adjoint (r t)) S t)
    (hw : HasDerivWithinAt w (-M (w t)+(2*⟪r t,M (w t)⟫_ℝ/‖r t‖^2) • r t) S t)
    (hr0 : r t ≠ 0) : HasDerivWithinAt (fun s => ⟪r s,w s⟫_ℝ) 0 S t := by
  apply (hr.inner ℝ hw).congr_deriv
  simp only [inner_add_right, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_neg_left, adjoint_inner_left]
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr0)
  field_simp
  ring

theorem rescaled_tangentPairing_zero (M : ℝ → Space →L[ℝ] Space)
    {r w : ℝ → Space} {t₀ a ε T : ℝ} {S : Set ℝ}
    (hmap : MapsTo (physicalTime t₀ a ε) (Icc 0 T) S)
    (hr : ∀ t ∈ S, HasDerivWithinAt r (-(M t).adjoint (r t)) S t)
    (hw : ∀ t ∈ S, HasDerivWithinAt w (-(M t) (w t)+
      (2*⟪r t,(M t) (w t)⟫_ℝ/‖r t‖^2) • r t) S t)
    (hr0 : ∀ τ ∈ Icc 0 T, r (physicalTime t₀ a ε τ) ≠ 0)
    (h0 : ⟪r t₀,w t₀⟫_ℝ = 0) :
    ∀ τ ∈ Icc 0 T, ⟪r (physicalTime t₀ a ε τ),w (physicalTime t₀ a ε τ)⟫_ℝ = 0 := by
  have hderiv : ∀ τ ∈ Icc 0 T, HasDerivWithinAt
      (fun s => ⟪r (physicalTime t₀ a ε s),w (physicalTime t₀ a ε s)⟫_ℝ) 0 (Icc 0 T) τ := by
    intro τ hτ
    have ht := hmap hτ
    simpa only [zero_mul, Function.comp_def] using
      (tangentPairing_hasDerivWithinAt (M (physicalTime t₀ a ε τ)) (hr _ ht)
        (hw _ ht) (hr0 τ hτ)).comp τ
          (physicalTime_hasDerivAt t₀ a ε τ).hasDerivWithinAt hmap
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun _ _ => (by simp : ‖(0:ℝ)‖ ≤ 0))
  intro τ hτ
  have h := hh τ hτ
  simpa only [physicalTime, mul_zero, add_zero, h0, sub_zero, zero_mul,
    norm_le_zero_iff] using h

end EulerPacketMovingFrame

end

/- Derived from OpenAI, NavierStokesAndEuler, Euler/PacketPhysicalStage.lean.
Revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, licensed under Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. Imports adapted for the Chaplygin project. -/

/-!
The physical ray and velocity equations, the actual parent rank-one
decomposition, and physical coefficient bounds imply relative amplification
for the scaled primary.  No scaled ODE, ray lower bound, or matrix-error
estimate is assumed.
-/

noncomputable section


namespace EulerPacketMovingFrame

open Set EulerSmoothLimit EulerPacketNormalizedPrimary EulerPacketRay
  EulerPacketStage EulerPacketPerturbation InnerProductSpace ContinuousLinearMap

theorem physical_stage_references
    {B B₁ M E : ℝ → Space →L[ℝ] Space} {m v r w : ℝ → Space}
    {c s₀ t₀ a ε σ Θ T G d lam : ℝ} {S : Set ℝ}
    (hσ : 0 < σ) (hσsmall : σ ≤ 1/4) (hT0 : 0 < T) (hT : T ≤ Θ)
    (ha : 1/2 ≤ a) (hε : 0 < ε) (hΘ : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hs₀ : s₀ ≠ 0) (hlam : 0 ≤ lam)
    (hsmall : 1000000*stabilityConstant*(16*(ε*Θ*(4*G)^2+d))*Θ^40 ≤ 1)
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
    (hU0 : scaledVelocity m v w t₀ a ε 0 0 = -lam)
    (hV0 : scaledVelocity m v w t₀ a ε 0 1 = 1) :
    let e := 16*(ε*Θ*(4*G)^2+d)
    let U := fun τ => scaledVelocity m v w t₀ a ε τ 0
    let V := fun τ => scaledVelocity m v w t₀ a ε τ 1
    ∃ F F₁ Z Z₁ : ℝ → ℝ,
      F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = lam ∧
      (∀ t, HasDerivAt F (F₁ t) t) ∧ (∀ t, HasDerivAt Z (Z₁ t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*F₁ s)
        (2*(1-σ^2*(σ^2*t^2))*F t) t) ∧
      (∀ t, HasDerivAt (fun s => (1+(σ^2*s^2)^2)*Z₁ s)
        (2*(1-σ^2*(σ^2*t^2))*Z t) t) ∧
      (∀ t ∈ Icc 0 T, |V t-Z t|+|U t+Z₁ t| ≤ 160000000*e*Θ^29*(1+lam)*F t) ∧
      (∀ t ∈ Icc 1 T, 0 < V t ∧ |V t/Z t-1| ≤ stabilityConstant*e*Θ^29 ∧
        |U t/V t+Z₁ t/Z t| ≤ 10*(stabilityConstant*e*Θ^29)) := by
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
  have hK : 1 ≤ stabilityConstant := le_trans (by norm_num) stabilityConstant_ge
  have hbase : 1000000*e*Θ^40 ≤ 1 := by
    have hnonneg := mul_nonneg (sub_nonneg.mpr hK) (mul_nonneg he (pow_nonneg hΘ0 40))
    change 1000000*stabilityConstant*e*Θ^40 ≤ 1 at hsmall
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
  exact controlled_stage_references_within hσ hσsmall hΘ hT0 hT he hε.le herr.1 hlam hsmall
    hRmc hAmc hCmc hP hQ hN (fun τ hτ => (hUV τ hτ).1) (fun τ hτ => (hUV τ hτ).2)
    hRclose (fun τ hτ => (herr.2 τ (hsub hτ)).2.1) (fun τ hτ => (herr.2 τ (hsub hτ)).2.2)
    hrInitial hU0 hV0

end EulerPacketMovingFrame

end
