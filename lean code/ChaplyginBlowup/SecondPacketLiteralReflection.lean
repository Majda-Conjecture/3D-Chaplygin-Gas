import ChaplyginBlowup.SecondPacketActualAmplitudeParity
import ChaplyginBlowup.ManuscriptPacketCutoffs

/-! Reflection of the same literal localized amplitude, phase and
physical normal on the second packet's entire closed window. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option maxRecDepth 14000 in
set_option maxHeartbeats 14500000 in
theorem FirstChildSecondRayParticleData.literal_second_packet_reflection
    {μ z U R Bflow Cnext seedTime absolute budget CH : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (data : FirstChildSecondRayParticleData child U R Bflow Cnext seedTime absolute budget Φ)
    (parity : ∀ t ∈ Icc (0:ℝ) child.nextPacketStop, ∀ x,
      child.flow.ρ t (-x) = child.flow.ρ t x ∧ child.flow.v t (-x) = -child.flow.v t x) :
    let T := child.nextPacketStop
    let L := μ*child.target
    let ℓ := Real.exp (-8*z^2)
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
    let b (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    ∀ α : ℝ,
    let a (w : SpaceTime) :=
      (μ*α*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
    ∀ t ∈ Icc (0:ℝ) T, ∀ x, φ (t,-x) = -φ (t,x) ∧ b (t,-x) = b (t,x) ∧ a (t,-x) = a (t,x) := by
  intro T L ℓ m₀ Y φ b hL hn ξ u hu α a t ht x
  have evenU := data.even_second_packet_amplitude hμ window parity hu
  have odd := (data.closed_particle_reflection hμ window parity).1
  obtain ⟨_,_,_,_,_,_,hY,_,_,_,_,_,_⟩ := data
  have invSmooth : ContDiff ℝ ∞ (fun x => Y (t,x)) := contDiffOn_univ.mp
    (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht,mem_univ x⟩))
  have invOdd : Function.Odd (fun x => Y (t,x)) := fun y => (odd t ht y).2
  have invAt : Y (t,-x) = -Y (t,x) := invOdd x
  have phase : φ (t,-x) = -φ (t,x) := by
    dsimp only [φ]
    rw [invAt,map_neg]
  have normal : b (t,-x) = b (t,x) := by
    dsimp only [b]
    rw [velocityJacobian_reflection_of_odd_slice invOdd (invSmooth.differentiable (by simp) x)]
  have hχ := (ManuscriptPacketCutoff.scaledSpatialCutoff_properties (Real.exp_pos (-8*z^2))).2.1
  have cutoffEven : ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (-Y (t,x)) =
      ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y (t,x)) := hχ (Y (t,x))
  have ts : μ*t ∈ Icc (0:ℝ) (μ*T) :=
    ⟨mul_nonneg hμ.le ht.1,mul_le_mul_of_nonneg_left ht.2 hμ.le⟩
  refine ⟨phase,normal,?_⟩
  change (μ*α*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y (t,-x))) • u (Y (t,-x)) (μ*t) =
    (μ*α*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y (t,x))) • u (Y (t,x)) (μ*t)
  rw [invAt,cutoffEven,evenU (Y (t,x)) (μ*t) ts]

end ChaplyginBlowup.Seed
