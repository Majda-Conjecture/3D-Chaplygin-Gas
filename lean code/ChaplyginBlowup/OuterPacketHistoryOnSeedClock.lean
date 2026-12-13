import ChaplyginBlowup.PhysicalPacketCurvatureOnSeedClock
import ChaplyginBlowup.ExactOuterNextWindowOnCorrectedParticles
import ChaplyginBlowup.SlowParticleHistoryEndpointFamily
import ChaplyginBlowup.RayParticleActivation

/-! One-ended pressure action and terminal transverse displacements
on the actual particles of a positive outer layer. -/

noncomputable section
open Set InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- The full packet ray matrices and the transverse endpoint family use
the same physical particles and the normal of the preceding exact frame. -/
def OuterPacketPositiveRayHistory {μ z : ℝ} {n : ℕ} (layer : ExactOuterLayer μ z n)
    (seedTime absolute : ℝ) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let S := μ*layer.nextPacketStop
  let L := μ*layer.target
  let X := slowParticleMap μ Φ
  let normal := EulerPacketCrossProduct.cross layer.normal layer.amplitudeDirection
  let m₀ := particleFlowActivationCovector X (L,0) normal
  SlowParticleHistoryAction μ L seedTime absolute 1 layer.flow Φ ∧
    SlowParticleRayMatrices μ S layer.flow Φ ∧ SlowParticleRayMatrices μ L layer.flow Φ ∧
    ‖normal‖ = 1 ∧ ‖m₀‖ = 1 ∧
    transportedPhaseCovector X m₀ (L,0) = ‖(velocityJacobian X (L,0)).adjoint normal‖⁻¹ • normal ∧
    ∃ hn : m₀ ≠ 0, SlowParticleHistoryEndpointFamily μ L layer.flow Φ m₀ hn

theorem OuterParentOnNextWindow.ray_history_on_seed_clock
    {μ z U R B C seedTime A aw err : ℝ} {n q : ℕ} {Z : SpaceTime → SoundState}
    {layer : ExactOuterLayer μ z n} {Φ : ℝ → Space ≃ₜ Space}
    (window : OuterParentOnNextWindow layer U R B C Φ)
    (correction : ClosedSeedNewtonSolution Z U aw R err q) (same : layer.flow = correction.flow)
    (hμ : 0 < μ) (seedClock : μ*U ≤ seedTime)
    (curvature : SlowPacketHistoryCurvature μ (μ*U) seedTime A 1 layer.flow) :
    ExactPhysicalPacketCurvature U (μ^2*A) (1/8) layer.flow ∧
      OuterPacketPositiveRayHistory layer seedTime A Φ := by
  have physical : ExactPhysicalPacketCurvature U (μ^2*A) (1/8) layer.flow := by
    rw [same] at curvature ⊢
    exact curvature.physical_curvature_on_exact_solution hμ seedClock correction.solves correction.closedSmooth
      (fun t x => (by norm_num : (0:ℝ) < 1/2).trans_le (correction.subsonic t x).1)
  refine ⟨physical,?_⟩
  unfold OuterPacketPositiveRayHistory
  intro S L X normal m₀
  have scale (t : ℝ) : μ*t/μ = t := mul_div_cancel_left₀ _ hμ.ne'
  have positive := mul_pos hμ window.target_pos
  have past := window.advance.le.trans window.target_before_stop.le
  have action := curvature.particle_action (by rwa [scale]) hμ window.target_pos past
    (window.stop_inside.le.trans_eq (scale U).symm) seedClock le_rfl window.particles
  have full : SlowParticleRayMatrices μ S layer.flow Φ := physical.slow_ray_matrices window.particles
    window.initial hμ (mul_pos hμ (window.target_pos.trans_le past)) window.stop_inside.le (scale _).le
  have short : SlowParticleRayMatrices μ L layer.flow Φ := physical.slow_ray_matrices window.particles
    window.initial hμ positive window.stop_inside.le ((scale _).le.trans past)
  have frame := EulerPacketMovingFrame.frame_orthonormal layer.normal layer.amplitudeDirection
    (by rw [real_inner_self_eq_norm_sq,layer.normalUnit]; norm_num)
    (by rw [real_inner_self_eq_norm_sq,layer.amplitudeUnit]; norm_num) layer.perpendicular
  have normN : ‖normal‖ = 1 := by simpa [normal,EulerPacketMovingFrame.frame] using frame.norm_eq_one (2 : Fin 3)
  have unit := (short.2.2 (0:Space) L ⟨positive.le,le_rfl⟩).1
  have normM : ‖m₀‖ = 1 := particleFlowActivationCovector_norm unit (norm_ne_zero_iff.mp (normN.trans_ne one_ne_zero))
  have nonzero : m₀ ≠ 0 := norm_ne_zero_iff.mp (normM.trans_ne one_ne_zero)
  exact ⟨action,full,short,normN,normM,transportedPhaseCovector_activation unit normal,nonzero,
    short.history_endpoint_family action m₀ nonzero⟩

end ChaplyginBlowup.Seed
