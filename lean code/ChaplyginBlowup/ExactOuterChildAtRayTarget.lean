import ChaplyginBlowup.SeedClosedNewtonSolution
import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.OpenAIGeometry.Assembly

/-! The next layer uses the original ray frame at the target of the
same closed Newton solution used for the physical comparison. -/

noncomputable section

open Set EulerPacketMovingFrame EulerPacketNormalizedPrimary

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

set_option maxHeartbeats 8500000 in
theorem ClosedSeedNewtonSolution.exists_exact_outer_child_at_ray_target
    {ι : Type*} {D : PhysicalGeometryData ι} {F F₁ Z Z₁ : ℝ → ℝ}
    (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
    {μ z T a R err : ℝ} {n q : ℕ} {U : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution U T a R err q)
    (hμ : 0 < μ) (hz : 1 ≤ z) (ha : 0 < a) (hR : 0 < R)
    (hTarget : 0 ≤ D.targetTime)
    (clock : D.targetTime/μ+6*outerSlowWidth z (n+1)/μ = T)
    (coupling : D.nextCoupling ∈ Icc (1/2:ℝ) 2)
    (tilt : D.nextTilt*(outerFrameScale z (n+1))^2 ∈ Icc (1/2:ℝ) 2) :
    ∃ child : ExactOuterLayer μ z (n+1),
      child.flow = correction.flow ∧ child.target = D.targetTime/μ ∧ child.target ∈ Icc 0 T ∧
      child.parentGradient = D.M D.center D.targetTime ∧
      child.normal = unit (D.r D.center D.targetTime) ∧
      child.amplitudeDirection = unit (D.w D.center D.targetTime) ∧
      child.coupling = D.nextCoupling ∧ child.tilt = D.nextTilt := by
  let t := D.targetTime/μ
  let M := D.M D.center D.targetTime
  let r := D.r D.center D.targetTime
  let w := D.w D.center D.targetTime
  have strength : 0 < ‖r‖*‖w‖ := geometry.target_positive
  have hr : r ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_mul] at strength
    exact (lt_irrefl 0) strength
  have hw : w ≠ 0 := by
    intro h
    rw [h,norm_zero,mul_zero] at strength
    exact (lt_irrefl 0) strength
  have atTarget : D.target ∈ Icc (0:ℝ) D.H :=
    ⟨div_nonneg (inv_nonneg.mpr D.y_pos.le) D.sigma_pos.le,D.target_le_horizon⟩
  have orthogonal := unit_inner_zero (geometry.ray_control D.center D.target atTarget).2.2
  have time : t ∈ Icc 0 T := by
    have window := (div_pos (mul_pos (by norm_num : (0:ℝ) < 6) (outerSlowWidth_pos hz (n+1))) hμ).le
    exact ⟨div_nonneg hTarget hμ.le,(le_add_of_nonneg_right window).trans_eq clock⟩
  obtain ⟨Mdecay,decay⟩ := correction.spatialDecay
  let child : ExactOuterLayer μ z (n+1) := {
    flow := correction.flow
    target := t
    parentGradient := M
    normal := unit r
    amplitudeDirection := unit w
    normalUnit := unit_norm hr
    amplitudeUnit := unit_norm hw
    perpendicular := orthogonal
    couplingRange := coupling
    tiltRange := tilt
    solves := by rw [clock]; exact correction.solves
    odd := by
      intro s hs x
      rw [clock] at hs
      exact (correction.reflection ⟨s,hs.1,hs.2.le⟩ x).2
    weighted := by
      refine ⟨a,R,Mdecay,ha,hR,?_⟩
      intro s hs x
      rw [clock] at hs
      exact decay ⟨s,hs.1,hs.2.le⟩ x
    initialRegularity := correction.spatialSobolev (leftEndpoint correction.solves.positiveTime.le) }
  exact ⟨child,rfl,rfl,time,rfl,rfl,rfl,rfl,rfl⟩

end ChaplyginBlowup.Seed
