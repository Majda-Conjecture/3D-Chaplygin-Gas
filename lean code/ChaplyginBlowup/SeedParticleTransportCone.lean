import ChaplyginBlowup.SeedParticleFlowDisplacement
import ChaplyginBlowup.LinearPathUniqueness

/-! A linear transport with zero initial data and a source supported in
an expanding ball stays inside the same moving ball, along the actual flow. -/

noncomputable section

open Set

namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 8500000 in
theorem particleMaterial_zero_outside_moving_sourceCone {T R c : ℝ}
    {X v : SpaceTime → Space} {B : SpaceTime → E →L[ℝ] E} {F U : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    (∀ t ∈ I, ∀ x, ∃ a, X (t,a) = x) →
    (∀ t ∈ I, ∀ a, HasDerivWithinAt (fun s => X (s,a)) (v (t,X (t,a))) I t) →
    (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ c) →
    ContinuousOn B S → DifferentiableOn ℝ U S →
    (∀ z ∈ S, fderivWithin ℝ U S z (1,v z) = B z (U z)+F z) →
    (∀ x, U (0,x) = 0) →
    (∀ s ∈ I, ∀ x, R+c*s < ‖x‖ → F (s,x) = 0) →
    ∀ t ∈ I, ∀ x, R+c*t < ‖x‖ → U (t,x) = 0 := by
  intro I S hOnto hFlow hVel hB hU hEq hInit hF t ht x hx
  obtain ⟨a,ha⟩ := hOnto t ht x
  let J := Icc (0:ℝ) t
  have hJI : J ⊆ I := Icc_subset_Icc le_rfl ht.2
  let γ (s : ℝ) := (s,X (s,a))
  have hΓ : MapsTo γ J S := fun s hs => ⟨hJI hs,mem_univ _⟩
  have hγ : ContinuousOn γ J := continuous_id.continuousOn.prodMk
    (fun s hs => ((hFlow s (hJI hs) a).mono hJI).continuousWithinAt)
  have hOutside (s : ℝ) (hs : s ∈ J) : R+c*s < ‖X (s,a)‖ := by
    have hd := particleFlow_displacement_le hFlow hVel (hJI hs) ht a
    rw [ha,abs_of_nonneg (sub_nonneg.mpr hs.2)] at hd
    have hn : ‖x‖ ≤ ‖x-X (s,a)‖+‖X (s,a)‖ := by
      calc
        _ = ‖(x-X (s,a))+X (s,a)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  let A : Trace t (E →L[ℝ] E) := ⟨fun s => B (γ s),continuousOn_iff_continuous_restrict.mp (hB.comp hγ hΓ)⟩
  let H : Trace t E := ⟨fun s => U (γ s),continuousOn_iff_continuous_restrict.mp (hU.continuousOn.comp hγ hΓ)⟩
  have hH := eq_linearPathSolution_of_hasDerivWithinAt ht.1 A (0:Trace t E) 0 H
    (hInit (X (0,a))) (fun s => by
      have hs := s.property
      have h := (hU (γ s) (hΓ hs)).hasFDerivWithinAt.comp_hasDerivWithinAt (s:ℝ)
        ((hasDerivWithinAt_id (s:ℝ) J).prodMk ((hFlow s (hJI hs) a).mono hJI)) hΓ
      change HasDerivWithinAt (fun r => U (γ r)) (fderivWithin ℝ U S (γ s) (1,v (γ s))) J s at h
      rw [hEq _ (hΓ hs),hF s (hJI hs) _ (hOutside s hs),add_zero] at h
      change HasDerivWithinAt (traceExtension ht.1 H) (A s (H s)+0) J s
      rw [add_zero]
      refine h.congr_of_mem (fun r hr => ?_) hs
      rw [traceExtension,projIcc_of_mem ht.1 hr]
      rfl)
  have hZ := eq_linearPathSolution_of_hasDerivWithinAt ht.1 A (0:Trace t E) 0 (0:Trace t E) rfl
    (fun s => by
      change HasDerivWithinAt (fun _ : ℝ => (0:E)) (A s 0+0) J s
      rw [map_zero,add_zero]
      exact hasDerivWithinAt_const _ _ _)
  have he := congrArg (fun f : Trace t E => f ⟨t,ht.1,le_rfl⟩) (hH.trans hZ.symm)
  change U (t,X (t,a)) = 0 at he
  simpa only [ha] using he

end ChaplyginBlowup.Ray
