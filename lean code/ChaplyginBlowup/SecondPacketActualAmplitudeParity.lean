import ChaplyginBlowup.SecondPacketParentReflection
import ChaplyginBlowup.ClosedHistoryAmplitudeUniqueness
import ChaplyginBlowup.RayForwardEvolution

/-! The normalized second amplitude is even on the actual full window.
Compare the same two reflected histories first, then use the original
homogeneous ray equation on the entire closed interval. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option maxRecDepth 14000 in
set_option maxHeartbeats 16000000 in
theorem FirstChildSecondRayParticleData.even_second_packet_amplitude
    {μ z U R Bflow Cnext seedTime absolute budget CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (data : FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ)
    (parity : ∀ t ∈ Icc (0:ℝ) child.nextPacketStop, ∀ x,
      child.flow.ρ t (-x) = child.flow.ρ t x ∧ child.flow.v t (-x) = -child.flow.v t x) :
    let L := μ*child.target
    let S := μ*child.nextPacketStop
    let X := slowParticleMap μ Φ
    let m₀ := particleFlowActivationCovector X (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
      IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
      ∀ a t, t ∈ Icc 0 S → u (-a) t = u a t := by
  intro L S X m₀ hL hn ξ u hu a t ht
  let I := Icc (0:ℝ) L
  let J := Icc (0:ℝ) S
  let Q := fixedTransverseFrame m₀ hn
  let M (a : Space) (τ : ℝ) := slowParticleVelocityGradient μ child.flow Φ (τ,a)
  let H (a : Space) (τ : ℝ) := slowPressureSpatialHessian μ child.flow (τ,Φ (τ/μ) a)
  let m (a : Space) (τ : ℝ) := transportedPhaseCovector X m₀ (τ,a)
  let Y (a : Space) := velocityJacobian X (L,a) (Q ξ)
  let P := secondPacketLowCoefficientCap μ z Cnext
  let K : ℝ≥0 := ⟨P,by unfold P secondPacketLowCoefficientCap; positivity⟩
  have last : L ≤ S := mul_le_mul_of_nonneg_left (window.2.1.le.trans window.2.2.2.2.1.le) hμ.le
  have sub : I ⊆ J := Icc_subset_Icc_right last
  have reflection := (data.closed_particle_reflection hμ window parity).2
  have reflectedM (τ : ℝ) (hτ : τ ∈ J) : M (-a) τ = M a τ := (reflection τ hτ a).2.1
  have reflectedN (τ : ℝ) (hτ : τ ∈ J) : m (-a) τ = m a τ := (reflection τ hτ a).2.2.2 m₀
  have reflectedH : EqOn (H (-a)) (H a) I := fun τ hτ => (reflection τ (sub hτ) a).2.2.1
  have reflectedY : Y (-a) = Y a :=
    congrArg (fun F : Space →L[ℝ] Space => F (Q ξ)) (reflection L ⟨hL.le,last⟩ a).1
  obtain ⟨hLeft,left⟩ := (hu (-a)).2.2
  obtain ⟨hRight,right⟩ := (hu a).2.2
  have left' : IsTransverseH1History hL hLeft (M (-a)) (m (-a)) (Y a) (u (-a)) := by
    rw [← reflectedY]
    exact left
  have past : EqOn (u (-a)) (u a) I :=
    closed_history_amplitude_eqOn_of_same_data hL hLeft hRight reflectedH
      (fun τ hτ => reflectedM τ (sub hτ)) (fun τ hτ => reflectedN τ (sub hτ)) left' right
  let B (p : SpaceTime) := amplitudeRhs (M a p.1) (m a p.1) p.2
  have coeff := data.low_label_coefficients hμ window
  have lip (s : ℝ) (hs : s ∈ J) : LipschitzWith K (fun y => B (s,y)) :=
    amplitudeRhs_lipschitz (M a s) (m a s) ((coeff s hs).1 a).2.2.1
  have reflectionRate (s : ℝ) (hs : s ∈ J) :
      HasDerivWithinAt (u (-a)) (B (s,u (-a) s)) J s := by
    have h := ((hu (-a)).1 s hs).2.2.1
    change HasDerivAt (u (-a)) (amplitudeRhs (M (-a) s) (m (-a) s) (u (-a) s)) s at h
    rw [reflectedM s hs,reflectedN s hs] at h
    exact h.hasDerivWithinAt
  have actualRate (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt (u a) (B (s,u a s)) J s :=
    (((hu a).1 s hs).2.2.1).hasDerivWithinAt
  exact (eqOn_closedParticlePaths_of_same_velocity B lip (past ⟨le_rfl,hL.le⟩) reflectionRate actualRate) ht

end ChaplyginBlowup.Seed
