import ChaplyginBlowup.SecondPacketComparisonsOnSelectedChild
import ChaplyginBlowup.SecondPacketExactCenterOnRay
import ChaplyginBlowup.CompletedProfileRecursiveCostOnOuterSchedule

/-! The second Newton trial at a specified cutoff on the physical first
layer. The mean, oscillation, phase and background enter the same sum. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev EulerPacketMovingFrame

/-- The first solver's actual closed physical ray and corrected layer at the
fixed order used to start the positive sequence. -/
def FixedOrderFirstNewtonOnSeed {μ X : ℝ} (q bLin : ℕ)
    (seed : ExactOuterLayer μ (X^(1/4:ℝ)) 0) (first : ExactOuterLayer μ (X^(1/4:ℝ)) 1) (R : ℝ) : Prop :=
  let z := X^(1/4:ℝ)
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  ∃ (hμ : 0 < μ) (K : ℝ) (ray : FirstOuterRayPhysicalFlow μ S (Real.exp (-8*z)) K (Function.uncurry seed.flow.v))
    (hf : 1 ≤ outerLayerFrequency z 0) (hR : 1 ≤ R) (b : ℕ) (hb : 6 ≤ b) (N : ℕ)
    (Rmean U Pparent P₀ ε Ch εsolver Csolver Bphys γ Cq Dq : ℝ),
    ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
    IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N Rmean U Pparent P₀ (Real.exp (z^(3/2:ℝ)/4))
      ε X Ch εsolver Csolver Bphys γ Cq Dq first

def SecondNewtonFiniteTrialOnFirstParent {μ z : ℝ} (first : ExactOuterLayer μ z 1)
    (N : ℕ) (Rcorr E : ℝ) (trial : SpaceTime → SoundState) (retained : Option (ℕ × ℝ) := none) : Prop :=
  let T := first.nextPacketStop
  let ℓ := Real.exp (-8*z^2)
  let freq := outerLayerFrequency z 1
  ∃ (Φ : ℝ → Space ≃ₜ Space) (hT : 0 < T), (∀ x, Φ 0 x = x) ∧ OuterCenterParticleFlow μ T first.flow Φ ∧
    let Y (w : SpaceTime) := (Φ w.1).symm w.2
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*first.target,0)
      (EulerPacketCrossProduct.cross first.normal first.amplitudeDirection)
    let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
    let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
    ∃ (CH : ℝ) (hL : 0 < μ*first.target) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2))
      (u : Space → ℝ → Space) (D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)) (F F₁ W W₁ : ℝ → ℝ),
      IsSecondPacketAmplitudeFamily (CH := CH) first Φ (hL := hL) m₀ hn ξ u ∧
      IsSecondPacketPhysicalGeometry first Φ u D F F₁ W W₁ ∧
      ∃ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
          (fun w : SpaceTime => (first.flow.ρ w.1 w.2)⁻¹) (Function.uncurry first.flow.v))
        (Ψ : ℝ → Space ≃ₜ Space) (g : Trace T ℝ) (Rmean U Ugrad : ℝ),
        EqOn Ψ Φ (Icc 0 T) ∧ 1 ≤ Rmean ∧ Rmean ≤ Rcorr ∧ 1 ≤ Ugrad ∧ Ugrad ≤ U ∧ U ≤ E*z^2 ∧
        (∀ t : Icc (0:ℝ) T, g t = physicalProfile W D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
        let old (w : SpaceTime) : SoundState := (coeff.V w,coeff.C w)
        let a (w : SpaceTime) := (μ*D.amplitude*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y w)) • u (Y w) (μ*w.1)
        ∃ P : ClosedSoundProfilePrefix T (5/4) Rmean N N (fun w => Ψ w.1 w.2) normal (Metric.closedBall 0 (ℓ/2))
          old φ (fun t => D.amplitude*g t) (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
          P.CommonCostBound U Ugrad ∧ trial = (fun w => old w+∑ i ∈ Finset.Icc 1 N,
            (freq⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph freq φ w))) ∧
          match retained with
          | none => True
          | some (k,δ) => ∀ (t : Icc (0:ℝ) T) {i m : ℕ}, i ≤ 3 → m+i ≤ k →
              P.retainedWordNormSum t i m ≤ freq^δ

end ChaplyginBlowup.Seed
