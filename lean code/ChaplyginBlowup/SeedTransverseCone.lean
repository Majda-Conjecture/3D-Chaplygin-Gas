import ChaplyginBlowup.SeedRayCoefficientGevrey
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.SeedParticleTransportCone

/-! Propagate the support of the actual forced transverse ray equation
in the moving ball, uniformly in the angle. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open Ray Seed

set_option maxHeartbeats 8000000 in
theorem forcedTransverse_zero_outside_movingCone {T R c : ℝ} (hT : 0 < T)
    {X v m : SpaceTime → Space} {k F : SpaceTime × ℝ → Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → (∀ z ∈ S, m z ≠ 0) →
    ContDiffOn ℝ ∞ k Ω →
    (∀ t ∈ I, ∀ x, ∃ y, X (t,y) = x) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t) →
    (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ c) →
    (∀ w ∈ Ω, fderivWithin ℝ (fun z => k (z,w.2)) S w.1 (1,v w.1) =
      amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w)+F w) →
    (∀ x θ, k ((0,x),θ) = 0) →
    (∀ t ∈ I, ∀ x, R+c*t < ‖x‖ → ∀ θ, F ((t,x),θ) = 0) →
    ∀ t ∈ I, ∀ x, R+c*t < ‖x‖ → ∀ θ, k ((t,x),θ) = 0 := by
  intro I S Ω hv hm hM hk hOnto hFlow hc hEq hInit hForce t ht x hx θ
  let J := velocityJacobian v
  let B (z : SpaceTime) := rayAmplitudeCoefficient (J z) (m z)
  have hJ : ContDiffOn ℝ ∞ J S := (closedSlab_spatialJacobian_time_derivative hT hv).1
  have hInv : ContDiffOn ℝ ∞ (fun z => (‖m z‖^2)⁻¹) S := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (hm.inner ℝ hm).inv (fun z hz => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hM z hz)))
  have hP : ContDiffOn ℝ ∞ (phaseLongitudinal ∘ m) S :=
    hInv.smul (((toSpanSingletonCLE (𝕜 := ℝ) (E := Space)).contDiff.comp_contDiffOn hm).clm_comp
      ((innerSL ℝ (E := Space)).contDiff.comp_contDiffOn hm))
  have hB : ContinuousOn B S := (((hP.clm_comp hJ).const_smul (2:ℝ)).sub hJ).continuousOn
  have hSlice : ContDiffOn ℝ ∞ (fun z => k (z,θ)) S :=
    hk.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun z hz => ⟨hz,mem_univ θ⟩)
  apply particleMaterial_zero_outside_moving_sourceCone (U := fun z => k (z,θ))
    (B := B) (F := fun z => F (z,θ)) hOnto hFlow hc hB (hSlice.differentiableOn (by simp))
    _ (fun y => hInit y θ) (fun s hs y hy => hForce s hs y hy θ) t ht x hx
  intro z hz
  exact (hEq (z,θ) ⟨hz,mem_univ θ⟩).trans (by rw [show B z (k (z,θ)) =
    amplitudeRhs (velocityJacobian v z) (m z) (k (z,θ)) from rayAmplitudeCoefficient_apply _ _ _])

end ChaplyginBlowup.Acoustic
