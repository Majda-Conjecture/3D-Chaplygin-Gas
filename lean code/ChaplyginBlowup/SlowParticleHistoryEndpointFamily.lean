import ChaplyginBlowup.ExactPacketSlowRayMatrices
import ChaplyginBlowup.ExactPacketParticleHistoryAction
import ChaplyginBlowup.RayHistoryMinimumOnClosedInterval
import ChaplyginBlowup.TransverseHistoryExactParticleFlow

/-! A single label frame prescribes transverse terminal displacements
for every particle on the positive history of the slow flow. -/

noncomputable section
open Set InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

def SlowParticleHistoryEndpointFamily (μ L : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space)
    (n : Space) (hn : n ≠ 0) : Prop :=
  let X := slowParticleMap μ Φ
  let R := fixedTransverseFrame n hn
  ∃ hL : 0 < L, ∀ a : Space,
    let F := velocityJacobian X (L,a)
    let M (s : ℝ) := slowParticleVelocityGradient μ f Φ (s,a)
    let H (s : ℝ) := slowPressureSpatialHessian μ f (s,Φ (s/μ) a)
    let m (s : ℝ) := transportedPhaseCovector X n (s,a)
    ∃ hH : ContinuousOn H (Icc 0 L),
      (∀ Y : Space, ⟪m L,Y⟫ = 0 → TransverseH1EndpointMinimum hL hH M m Y) ∧
      ∀ ξT : EuclideanSpace ℝ (Fin 2), TransverseH1EndpointMinimum hL hH M m (F (R ξT))

theorem SlowParticleRayMatrices.history_endpoint_family
    {μ L seedTime absolute budget : ℝ} {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (matrices : SlowParticleRayMatrices μ L f Φ)
    (action : SlowParticleHistoryAction μ L seedTime absolute budget f Φ)
    (n : Space) (hn : n ≠ 0) :
    SlowParticleHistoryEndpointFamily μ L f Φ n hn := by
  obtain ⟨hL,_K,_positive,_clock,history⟩ := action
  obtain ⟨_regular,_start,each⟩ := matrices
  refine ⟨hL,?_⟩
  intro a F M H m
  obtain ⟨continuousH,_bound,energy⟩ := history a
  have minimum (Y : Space) (plane : ⟪m L,Y⟫ = 0) : TransverseH1EndpointMinimum hL continuousH M m Y :=
    exists_transverseHistoryH1_minimizer_of_closed_rates hL continuousH
      (fun t ht => (each a t ht).2.1) (fun t ht => (each a t ht).2.2.2.2.1)
      (fun t ht => ((each a t ht).2.2.2.2.2 n hn).2.2)
      (fun t ht => ((each a t ht).2.2.2.2.2 n hn).2.1)
      (fun w left => (energy w left).1) Y plane
  refine ⟨continuousH,minimum,?_⟩
  intro ξT
  let R := fixedTransverseFrame n hn
  have member : R ξT ∈ Set.range R := ⟨ξT,rfl⟩
  rw [range_fixedTransverseFrame] at member
  apply minimum
  exact (transportedPhaseCovector_pairing (each a L ⟨hL.le,le_rfl⟩).1 n (R ξT)).trans member

end ChaplyginBlowup.Seed
