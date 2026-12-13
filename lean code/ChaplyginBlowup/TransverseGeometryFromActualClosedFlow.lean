import ChaplyginBlowup.TransverseGeometryPhysicalPropagator
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.RayFromParticleFlow

/-! Use the actual spatial differential in the geometric propagation
estimate. The physical Gram generator supplies the slow comparison
without an independently chosen slow evolution or frame. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev Variational EulerLinearDuhamel EulerPacketMovingFrame

variable {E L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9500000 in
theorem PhysicalGeometryConclusion.normalized_gramPropagator_bound_from_closedFlow
    {D : PhysicalGeometryData L} {f₀ f₁ Z Z₁ : ℝ → ℝ}
    (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁) (y : L) (x : Space)
    {T μ : ℝ} (hT : 0 ≤ T) (hμ : 0 < μ) (hSlab : D.S ⊆ Icc 0 (μ*T))
    (hEnd : μ*T ≤ D.time D.H) (s : Icc (0:ℝ) T) (hStart : D.t₀ = μ*(s:ℝ))
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (R : E →ₗᵢ[ℝ] Space) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hR : range R = {a : Space | ⟪m₀,a⟫ = 0})
    (hM : ∀ t : Icc (0:ℝ) T, μ*(t:ℝ) ∈ D.S →
      velocityJacobian v (flowLift X (t,x)) = μ • D.M y (μ*t))
    (hm : ∀ t : Icc (0:ℝ) T, μ*(t:ℝ) ∈ D.S →
      D.r y (μ*t) = transportedPhaseCovector X m₀ (t,x))
    {K : ℝ} (hK : 0 < K)
    (hDiff : ∀ t : Icc (0:ℝ) T, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K)
    {B : Trace T (E →L[ℝ] E)} (U : Evolution T hT B) :
    let Q (t : Icc (0:ℝ) T) := (velocityJacobian X (t,x)).comp R.toContinuousLinearMap
    let Q₁ (t : Icc (0:ℝ) T) := (velocityJacobian v (flowLift X (t,x))).comp (Q t)
    let P (t : Icc (0:ℝ) T) := (Ring.inverse (gramOperator (Q t))).comp (Q t).adjoint
    (∀ t, B t = -(2:ℝ) • (P t).comp (Q₁ t)) →
    let g := geometryActivationWeight hGeometry hμ.le hEnd
    (∀ t, 0 < g t) ∧ (∀ t, t ≤ s → g t = 1) ∧
      ∀ l t : Icc (0:ℝ) T, s ≤ l → l ≤ t →
        ‖U.propagator t l‖ ≤ (K^2*(560*D.Θ^10/D.ε))*g t/g l := by
  intro Q Q₁ P hB g
  refine ⟨geometryActivationWeight_pos hGeometry hμ.le hEnd,?_,?_⟩
  · intro t ht
    apply geometryActivationWeight_eq_one hGeometry hμ.le hEnd t
    rw [hStart]
    exact mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ (s:ℝ) from ht) hμ.le
  have hPhys (r : ℝ) (hr : r ∈ D.S) : r/μ ∈ Icc (0:ℝ) T :=
    ⟨div_nonneg (hSlab hr).1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm] using (hSlab hr).2)⟩
  let t₀ (r : ℝ) := projIcc 0 T hT (r/μ)
  have ht₀ (r : ℝ) (hr : r ∈ D.S) : (t₀ r:ℝ) = r/μ :=
    congrArg Subtype.val (projIcc_of_mem hT (hPhys r hr))
  have htμ (r : ℝ) (hr : r ∈ D.S) : μ*(t₀ r:ℝ) = r := by
    rw [ht₀ r hr]
    field_simp [hμ.ne']
  let J (t : Icc (0:ℝ) T) := velocityJacobian X (t,x)
  let Ji (t : Icc (0:ℝ) T) := inverseFlowJacobian X (t,x)
  have hL (t : Icc (0:ℝ) T) : (J t).comp (Ji t) = ContinuousLinearMap.id ℝ Space :=
    Ring.mul_inverse_cancel _ (hFlow.jacobian_isUnit t x)
  have hR' (t : Icc (0:ℝ) T) : (Ji t).comp (J t) = ContinuousLinearMap.id ℝ Space :=
    Ring.inverse_mul_cancel _ (hFlow.jacobian_isUnit t x)
  let F (r : ℝ) : Space ≃L[ℝ] Space :=
    ContinuousLinearEquiv.equivOfInverse' (J (t₀ r)) (Ji (t₀ r)) (hL _) (hR' _)
  have hF (r : ℝ) : (F r).toContinuousLinearMap = J (t₀ r) := rfl
  have hFi (r : ℝ) : (F r).symm.toContinuousLinearMap = Ji (t₀ r) := rfl
  have hK' (r : ℝ) (_ : r ∈ D.S) : ‖(F r).toContinuousLinearMap‖ ≤ K ∧
      ‖(F r).symm.toContinuousLinearMap‖ ≤ K := by
    rw [hF,hFi]
    exact hDiff (t₀ r)
  have hNormal (r : ℝ) (hr : r ∈ D.S) : D.r y r = (F r).symm.toContinuousLinearMap.adjoint m₀ := by
    have hh := hm (t₀ r) (by rwa [htμ r hr])
    rw [htμ r hr] at hh
    exact hh
  have hRate (r : ℝ) (hr : r ∈ D.S) : HasDerivWithinAt (fun u => (F u).toContinuousLinearMap)
      ((D.M y r).comp (F r).toContinuousLinearMap) D.S r := by
    have hInner : HasDerivAt (fun u : ℝ => u/μ) μ⁻¹ r := by
      simpa only [one_div,id_eq] using (hasDerivAt_id r).div_const μ
    have hOuter : HasDerivWithinAt (fun u => velocityJacobian X (u,x))
        (velocityJacobian v (flowLift X (t₀ r,x))*velocityJacobian X (t₀ r,x)) (Icc 0 T) (r/μ) := by
      rw [← ht₀ r hr]
      exact hFlow.jacobian_rate (t₀ r) x
    have h := hOuter.scomp r
      (show HasDerivWithinAt (fun u : ℝ => u/μ) μ⁻¹ D.S r from hInner.hasDerivWithinAt) hPhys
    have hM' := hM (t₀ r) (by rwa [htμ r hr])
    rw [hM',htμ r hr] at h
    change HasDerivWithinAt (fun u => velocityJacobian X (u/μ,x))
      (μ⁻¹ • (μ • D.M y r).comp (J (t₀ r))) D.S r at h
    rw [ContinuousLinearMap.smul_comp,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul] at h
    rw [hF]
    apply h.congr_of_mem _ hr
    intro u hu
    rw [hF]
    change velocityJacobian X (t₀ u,x) = velocityJacobian X (u/μ,x)
    rw [ht₀ u hu]
  have hCoeff (t : Icc (0:ℝ) T) (ht : μ*(t:ℝ) ∈ D.S) (z : E) :
      B t z = -(2*μ) • Ring.inverse (gramOperator ((F (μ*t)).toContinuousLinearMap.comp R.toContinuousLinearMap))
        (((F (μ*t)).toContinuousLinearMap.comp R.toContinuousLinearMap).adjoint
          (D.M y (μ*t) (((F (μ*t)).toContinuousLinearMap.comp R.toContinuousLinearMap) z))) := by
    have he : t₀ (μ*t) = t := by
      apply Subtype.ext
      rw [ht₀ _ ht]
      field_simp [hμ.ne']
    rw [hF,he,hB]
    change (-(2:ℝ) • (P t).comp (Q₁ t)) z = -(2*μ) • (P t) (D.M y (μ*t) (Q t z))
    have hQ₁ (t : Icc (0:ℝ) T) (ht : μ*(t:ℝ) ∈ D.S) : Q₁ t = (μ • D.M y (μ*t)).comp (Q t) := by
      dsimp only [Q₁]
      rw [hM t ht]
    rw [hQ₁ t ht]
    simp only [smul_apply,comp_apply,map_smul,smul_smul,neg_mul]
  intro l t hl hlt
  exact PhysicalGeometryConclusion.normalized_propagator_bound_of_physicalGenerator hGeometry y hT hμ hSlab hEnd
    F R m₀ hm₀ hR hNormal hRate hK hK' U hCoeff l t
    (hStart.trans_le (mul_le_mul_of_nonneg_left (show (s:ℝ) ≤ (l:ℝ) from hl) hμ.le)) hlt

set_option maxHeartbeats 9500000 in
/-- The same activation trace and relative bound apply uniformly to the
physical Gram evolutions on the label ball. -/
theorem PhysicalGeometryConclusion.normalized_gramPropagator_family_from_closedFrames
    {ℓ T μ : ℝ} {D : PhysicalGeometryData (Metric.closedBall (0:Space) (ℓ/2))}
    {f₀ f₁ Z Z₁ : ℝ → ℝ} (hGeometry : PhysicalGeometryConclusion D f₀ f₁ Z Z₁)
    (hT : 0 ≤ T) (hμ : 0 < μ) (hSlab : D.S ⊆ Icc 0 (μ*T))
    (hEnd : μ*T ≤ D.time D.H) (s : Icc (0:ℝ) T) (hStart : D.t₀ = μ*(s:ℝ))
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (R : E →ₗᵢ[ℝ] Space) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hR : range R = {a : Space | ⟪m₀,a⟫ = 0})
    (hM : ∀ (y : Metric.closedBall (0:Space) (ℓ/2)) (t : Icc (0:ℝ) T), μ*(t:ℝ) ∈ D.S →
      velocityJacobian v (flowLift X (t,y.val)) = μ • D.M y (μ*t))
    (hm : ∀ (y : Metric.closedBall (0:Space) (ℓ/2)) (t : Icc (0:ℝ) T), μ*(t:ℝ) ∈ D.S →
      D.r y (μ*t) = transportedPhaseCovector X m₀ (t,y.val))
    {K : ℝ} (hK : 0 < K)
    (hDiff : ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ t : Icc (0:ℝ) T,
      ‖velocityJacobian X (t,y)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,y)‖ ≤ K)
    (Q Q₁ : Space → Trace T (E →L[ℝ] Space))
    (hQ : ∀ x (t : Icc (0:ℝ) T), Q x t = (velocityJacobian X (t,x)).comp R.toContinuousLinearMap)
    (hQ₁ : ∀ x (t : Icc (0:ℝ) T), Q₁ x t =
      (velocityJacobian v (flowLift X (t,x))).comp (Q x t)) :
    let g := geometryActivationWeight hGeometry hμ.le hEnd
    let J := K^2*(560*D.Θ^10/D.ε)
    (∀ t, 0 < g t) ∧ (∀ t : Icc (0:ℝ) T, t ≤ s → g t = 1) ∧
      ∀ y ∈ Metric.closedBall (0:Space) (ℓ/2), ∀ (B : Trace T (E →L[ℝ] E)) (U : Evolution T hT B),
        (∀ t, B t = -(2:ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
        ∀ l t : Icc (0:ℝ) T, s ≤ l → l ≤ t → ‖U.propagator t l‖ ≤ J*g t/g l := by
  intro g J
  refine ⟨geometryActivationWeight_pos hGeometry hμ.le hEnd,?_,?_⟩
  · intro t ht
    apply geometryActivationWeight_eq_one hGeometry hμ.le hEnd t
    rw [hStart]
    exact mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ (s:ℝ) from ht) hμ.le
  · intro y hy B U hB
    exact (PhysicalGeometryConclusion.normalized_gramPropagator_bound_from_closedFlow hGeometry ⟨y,hy⟩ y hT hμ hSlab hEnd s
      hStart hFlow R hm₀ hR (hM ⟨y,hy⟩) (hm ⟨y,hy⟩) hK (hDiff y hy) U (fun t => by
        rw [hB t,hQ₁ y t,hQ y t])).2.2

end ChaplyginBlowup.Ray
