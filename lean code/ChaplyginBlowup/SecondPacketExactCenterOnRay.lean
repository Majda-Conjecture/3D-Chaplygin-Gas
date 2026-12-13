import ChaplyginBlowup.SecondPacketActualForwardGeometry
import ChaplyginBlowup.ExactPacketCenterShear
import ChaplyginBlowup.RayTargetCompressionOnActivationClock
import ChaplyginBlowup.ExactOuterNextWindowOnCorrectedParticles
import ChaplyginBlowup.ExactOuterLayerFixedCenter
import ChaplyginBlowup.OuterPositiveActivationRemainder

/-! The exact central rank-one shear at every closed time of the actual
second packet, on its transported covector and positive-history amplitude. -/

noncomputable section
open Set Filter InnerProductSpace EulerPacketNormalizedPrimary
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketMovingFrame

/-- The closed particle family used for an exact center shear, including
the actual Riccati rate and the origin of its physical coordinates. -/
structure OuterCenterParticleFlow (μ T : ℝ) (f : Flow) (Φ : ℝ → Space ≃ₜ Space) : Prop
    extends ClosedSlabFlowRegularity T (fun w => Φ w.1 w.2) (Function.uncurry f.v) where
  forward : ContDiffOn ℝ ∞ (fun w : SpaceTime => Φ w.1 w.2) (Icc 0 T ×ˢ (univ : Set Space))
  inverse : ContDiffOn ℝ ∞ (fun w : SpaceTime => (Φ w.1).symm w.2) (Icc 0 T ×ˢ (univ : Set Space))
  origin : ∀ t ∈ Icc (0:ℝ) T, Φ t 0 = 0
  rates : SlowParticleRayMatrices μ (μ*T) f Φ

def SecondPacketExactCenterOnRay {μ z : ℝ} (first : ExactOuterLayer μ z 1)
    (next : ExactOuterLayer μ z 2) : Prop :=
  let T := first.nextPacketStop
  let I := Icc (0:ℝ) T
  let ν := Real.exp (-8*z^2)
  let freq := outerLayerFrequency z 1
  ∃ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) ∧
    OuterCenterParticleFlow μ T first.flow Φ ∧
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*first.target,0)
      (EulerPacketCrossProduct.cross first.normal first.amplitudeDirection)
    let m (s : I) := (velocityJacobian (fun w : SpaceTime => (Φ w.1).symm w.2) (s,0)).adjoint m₀
    ∃ (CH : ℝ) (hL : 0 < μ*first.target) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2))
      (u : Space → ℝ → Space) (D : PhysicalGeometryData (Metric.closedBall (0:Space) ν)) (F F₁ W W₁ : ℝ → ℝ),
      IsSecondPacketAmplitudeFamily (CH := CH) first Φ (hL := hL) m₀ hn ξ u ∧
      IsSecondPacketPhysicalGeometry first Φ u D F F₁ W W₁ ∧
      let amp (s : I) := u 0 (μ*s)
      let h (s : I) := D.amplitude*(‖m s‖*‖amp s‖)/ν
      ∃ t : I, (t:ℝ) = next.target ∧ next.normal = unit (m t) ∧
        next.amplitudeDirection = unit (amp t) ∧ h t = outerShearSize z 2 ∧
        ⟪next.normal,next.parentGradient next.normal⟫_ℝ ≤ -(40*(μ*next.target-μ*first.target))⁻¹ ∧
        (|first.coupling-1| ≤ 22*(outerFrameScale z 0 ^ 4)⁻¹ ∧
          |next.coupling/first.coupling-1| ≤ 22*(outerFrameScale z 1 ^ 4)⁻¹) ∧
        ∃ E : I → Space →L[ℝ] Space, ∀ s,
          ‖E s‖ ≤ freq^(-(1/4):ℝ) ∧ spatialMatrixFrobeniusNorm (E s) ≤ freq^(-(1/4):ℝ) ∧
          μ⁻¹ • fderiv ℝ (next.flow.v s) 0 = μ⁻¹ • fderiv ℝ (first.flow.v s) 0+
            h s • (innerSL ℝ (unit (m s))).smulRight (unit (amp s))+E s

theorem SecondPacketExactCenterOnRay.activation_compression {μ z : ℝ}
    {first : ExactOuterLayer μ z 1} {next : ExactOuterLayer μ z 2}
    (ray : SecondPacketExactCenterOnRay first next) :
    ⟪next.normal,next.parentGradient next.normal⟫_ℝ ≤ -(40*(μ*next.target-μ*first.target))⁻¹ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,signed,_⟩ := ray
  exact signed

theorem SecondPacketExactCenterOnRay.coupling_steps {μ z : ℝ} {first : ExactOuterLayer μ z 1}
    {next : ExactOuterLayer μ z 2} (ray : SecondPacketExactCenterOnRay first next) :
    |first.coupling-1| ≤ 22*(outerFrameScale z 0 ^ 4)⁻¹ ∧
    |next.coupling/first.coupling-1| ≤ 22*(outerFrameScale z 1 ^ 4)⁻¹ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ratios,_⟩ := ray
  exact ratios

/-- On the manuscript Mach scale any fixed positive relative tolerance
absorbs the parent matrix of this second packet at activation. -/
theorem eventually_second_packet_activation_remainder_at_mach {D ζ : ℝ}
    (hD : 0 < D) (hζ : 0 < ζ) (B : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ} {cost : ℝ} {first : ExactOuterLayer μ z 1} {next : ExactOuterLayer μ z 2},
      ExactOuterLayerUpdate q B cost first next → SecondPacketExactCenterOnRay first next →
      ∀ E : Space →L[ℝ] Space, ‖E‖ ≤ 1 →
        ⟪(next.parentGradient+E) next.normal,next.normal⟫_ℝ ≤ -1 ∧
        ‖next.parentGradient+E‖ ≤ ζ*outerShearSize z 2 ∧
        spatialMatrixFrobeniusNorm (next.parentGradient+E) ≤ ζ*outerShearSize z 2 := by
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have fast := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  filter_upwards [self_mem_nhdsWithin,fast.eventually (eventually_outer_positive_activation_remainder hζ B)]
    with μ hμ paid
  intro z q cost first next step ray
  exact paid (show 0 < μ from hμ) step ray.activation_compression

/-- The normalized flow on the next window fixes the Eulerian origin.
The matrix in the slow particle equation is the physical center
Jacobian of that same child at the corresponding time. -/
theorem OuterParentOnNextWindow.center_on_physical_particles
    {μ z R Bflow Cnext B cost : ℝ} {n q : ℕ}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
    {Φ : ℝ → Space ≃ₜ Space} (window : OuterParentOnNextWindow child parent.nextPacketStop R Bflow Cnext Φ)
    (hμ : 0 < μ) (update : ExactOuterLayerUpdate q B cost parent child) :
    (∀ t ∈ Icc (0:ℝ) child.nextPacketStop, Φ t 0 = 0 ∧ (Φ t).symm 0 = 0) ∧
    ∀ τ ∈ Icc (0:ℝ) (μ*child.nextPacketStop), slowParticleVelocityGradient μ child.flow Φ (τ,0) =
      μ⁻¹ • fderiv ℝ (child.flow.v (τ/μ)) 0 := by
  have clock : child.target+6*outerSlowWidth z (n+1)/μ = parent.nextPacketStop := by rw [update.nextTarget]; rfl
  have origin := child.closed_particles_fix_origin window.solves.positiveTime
    (window.stop_inside.trans_eq clock.symm) (window.initial 0) window.particles window.inverse
  refine ⟨origin,?_⟩
  intro τ hτ
  have physical : τ/μ ∈ Icc (0:ℝ) child.nextPacketStop :=
    ⟨div_nonneg hτ.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm μ] using hτ.2)⟩
  rw [slowParticleVelocityGradient_eq_scaled,(origin _ physical).1]
  rfl

end ChaplyginBlowup.Seed
