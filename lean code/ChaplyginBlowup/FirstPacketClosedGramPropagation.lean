import ChaplyginBlowup.FirstPacketActualParentFlow
import ChaplyginBlowup.TransverseGeometryFromActualClosedFlow
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.TransverseHistoryExactParticleFlow

/-! The Gram estimate uses the same activation profile selected with
the first packet, and the same closed inverse flow and velocity. -/

noncomputable section
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Variational EulerLinearDuhamel EulerPacketMovingFrame
local notation "P₂" => EuclideanSpace ℝ (Fin 2)
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

theorem FirstOuterRayPhysicalFlow.closed_inverse_gram_propagation
    {μ S ℓ K m : ℝ} {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (coeff : ClosedSoundVelocityRepresentatives ray.time_pos m c v)
    (Φ : ℝ → Space ≃ₜ Space) (same : EqOn Φ ray.maps (Icc 0 (S/μ)))
    (hμ : 0 < μ) (hℓ : 0 ≤ ℓ) (hK : 0 < K) (hn₀ : n₀ ≠ 0)
    {F F₁ Z Z₁ : ℝ → ℝ} (geometry : PhysicalGeometryConclusion ray.data F F₁ Z Z₁)
    (hEnd : μ*(S/μ) ≤ ray.data.time ray.data.H) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let X (w : SpaceTime) := Φ w.1 w.2
    let R₀ := fixedTransverseFrame n₀ hn₀
    let s := leftEndpoint ray.time_pos.le
    let g := geometryActivationWeight geometry hμ.le hEnd
    let J := K^2*(560*ray.data.Θ^10/ray.data.ε)
    (∀ t, 0 < g t) ∧ (∀ t : I, t ≤ s → g t = 1) ∧
    ∀ (Q Q₁ : Space → Trace T (P₂ →L[ℝ] Space)),
      (∀ x (t : I), Q x t = (velocityJacobian X (t,x)).comp R₀.toContinuousLinearMap) →
      (∀ x (t : I), Q₁ x t = (velocityJacobian coeff.V (flowLift X (t,x))).comp (Q x t)) →
      ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2),
        ∀ (B : Trace T (P₂ →L[ℝ] P₂)) (U : Evolution T ray.time_pos.le B),
          (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
          ∀ l t : I, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J*g t/g l := by
  intro T I X R₀ s g J
  have hScale : μ*T = S := by
    dsimp only [T]
    field_simp
  have hSlab : ray.data.S ⊆ Icc 0 (μ*T) := by rw [ray.window,hScale]
  have hStart : ray.data.t₀ = μ*(s:ℝ) := ray.start.trans (mul_zero μ).symm
  refine ⟨geometryActivationWeight_pos geometry hμ.le hEnd,
    fun t ht => geometryActivationWeight_eq_one geometry hμ.le hEnd t
      ((mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ (s:ℝ) from ht) hμ.le).trans_eq hStart.symm),
    fun Q Q₁ hQ hQ₁ y hy B U hB => ?_⟩
  have hQ₀ (x : Space) (t : I) : Q x t =
      (velocityJacobian (fun w : SpaceTime => ray.maps w.1 w.2) (t,x)).comp R₀.toContinuousLinearMap := by
    simpa only [X,velocityJacobian,same t.property] using hQ x t
  have hQ₁₀ (x : Space) (t : I) : Q₁ x t =
      (velocityJacobian v (t,ray.maps t x)).comp (Q x t) := by
    simpa only [X,flowLift,velocityJacobian,same t.property,
      eq_spatial_slice_of_eqOn coeff.velocity_agree t.property] using hQ₁ x t
  have hy₀ : y ∈ Metric.closedBall (0:Space) ℓ :=
    Metric.closedBall_subset_closedBall (by linarith only [hℓ]) hy
  refine (Ray.PhysicalGeometryConclusion.normalized_gramPropagator_bound_from_closedFlow geometry ⟨y,hy₀⟩ y
    ray.time_pos.le hμ hSlab hEnd s hStart ray.regular R₀ hn₀
    (range_fixedTransverseFrame n₀ hn₀) (fun t _ => ray.gradient t ⟨y,hy₀⟩)
    (fun t _ => ray.phaseNormal t ⟨y,hy₀⟩) hK (fun t => ray.distortion t y) U ?_).2.2
  exact fun t => by simpa only [hQ₁₀,hQ₀,flowLift] using hB t

end ChaplyginBlowup.Seed
