import ChaplyginBlowup.LagrangianFlowBounds
import ChaplyginBlowup.RayForwardEvolution

/-! The ray of Lemma 6.1 on the actual initialized particle flow.
The inverse transpose is taken from the spatial derivative of that same
flow; its invertibility and time equation are proved from the flow equation. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- Transport a fixed label covector by the inverse transpose of the actual flow. -/
def transportedPhaseCovector (X : SpaceTime → Space) (m₀ : Space) (z : SpaceTime) : Space :=
  (inverseFlowJacobian X z).adjoint m₀

theorem transportedPhaseCovector_initial {X : SpaceTime → Space}
    (hinit : ∀ a, X (0, a) = a) (m₀ a : Space) :
    transportedPhaseCovector X m₀ (0, a) = m₀ := by
  have hF : velocityJacobian X (0, a) = 1 := by
    change fderiv ℝ (fun b => X (0, b)) a = _
    rw [show (fun b => X (0, b)) = id from funext hinit, fderiv_id]
    rfl
  simp only [transportedPhaseCovector, inverseFlowJacobian, hF, Ring.inverse_one,
    adjoint_one]
  rfl

/-- The transported covector pairs with the differential of the same flow. -/
theorem transportedPhaseCovector_pairing {X : SpaceTime → Space} {z : SpaceTime}
    (hF : IsUnit (velocityJacobian X z)) (m₀ e : Space) :
    ⟪transportedPhaseCovector X m₀ z, velocityJacobian X z e⟫_ℝ = ⟪m₀, e⟫_ℝ := by
  rw [transportedPhaseCovector, adjoint_inner_left]
  have h := congrArg (fun A : Space →L[ℝ] Space => A e)
    (Ring.inverse_mul_cancel _ hF)
  change inverseFlowJacobian X z (velocityJacobian X z e) = e at h
  exact congrArg (inner ℝ m₀) h

theorem transportedPhaseCovector_pullback {X : SpaceTime → Space} {z : SpaceTime}
    (hF : IsUnit (velocityJacobian X z)) (m₀ : Space) :
    (velocityJacobian X z).adjoint (transportedPhaseCovector X m₀ z) = m₀ := by
  apply ext_inner_right ℝ
  intro e
  rw [adjoint_inner_left]
  exact transportedPhaseCovector_pairing hF m₀ e

section Flow

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)

include hO hU hX hv hmap hflow in
theorem transportedPhaseCovector_hasDerivAt {t : ℝ} {a : Space}
    (ht : (t, a) ∈ O) (hF : IsUnit (velocityJacobian X (t, a))) (m₀ : Space) :
    HasDerivAt (fun s => transportedPhaseCovector X m₀ (s, a))
      (-(velocityJacobian v (flowLift X (t, a))).adjoint
        (transportedPhaseCovector X m₀ (t, a))) t := by
  let A : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
  have hP := inverseFlowJacobian_hasDerivAt hO hU hX hv hmap hflow ht hF
  have h : HasDerivAt (fun s => transportedPhaseCovector X m₀ (s, a))
      ((-(inverseFlowJacobian X (t, a) *
        velocityJacobian v (flowLift X (t, a)))).adjoint m₀) t :=
    ((ContinuousLinearMap.apply ℝ Space m₀).comp A).hasFDerivAt.comp_hasDerivAt t hP
  apply h.congr_deriv
  simp only [transportedPhaseCovector, mul_def, map_neg, adjoint_comp,
    neg_apply, comp_apply]

include hO hU hX hv hmap hflow in
/-- On a closed slab, an initialized particle flow produces the nonvanishing
ray and its exact time equation, without an independent deformation hypothesis. -/
theorem particleFlow_ray (hinit : ∀ a, X (0, a) = a)
    {T : ℝ} {a m₀ : Space} (hSlab : ∀ t ∈ Icc 0 T, (t, a) ∈ O) (hm₀ : m₀ ≠ 0) :
    transportedPhaseCovector X m₀ (0, a) = m₀ ∧
    ∀ t ∈ Icc 0 T,
      transportedPhaseCovector X m₀ (t, a) ≠ 0 ∧
      HasDerivAt (fun s => transportedPhaseCovector X m₀ (s, a))
        (-(velocityJacobian v (flowLift X (t, a))).adjoint
          (transportedPhaseCovector X m₀ (t, a))) t := by
  refine ⟨transportedPhaseCovector_initial hinit m₀ a, fun t ht => ?_⟩
  have hXd := (hX.contDiffAt (hO.mem_nhds (hSlab t ht))).differentiableAt (by simp)
  have hdet := flowDeterminant_pos hO hU hX hv hmap hflow hinit hSlab ht
  have hF := flowJacobian_isUnit hXd hdet.ne'
  refine ⟨?_, transportedPhaseCovector_hasDerivAt hO hU hX hv hmap hflow
    (hSlab t ht) hF m₀⟩
  intro hz
  have h := transportedPhaseCovector_pairing hF m₀ m₀
  rw [hz, inner_zero_left, real_inner_self_eq_norm_sq] at h
  exact hm₀ (norm_eq_zero.mp ((sq_eq_zero_iff).mp h.symm))

include hO hU hX hv hmap hflow in
/-- A transverse amplitude is evolved with the actual velocity gradient and
the inverse-transpose ray on the same particle trajectory. -/
theorem particleFlow_exists_transverse_amplitude (hinit : ∀ a, X (0, a) = a)
    {T t₀ : ℝ} {a m₀ u₀ : Space} (ht₀ : t₀ ∈ Icc 0 T)
    (hSlab : ∀ t ∈ Icc 0 T, (t, a) ∈ O) (hm₀ : m₀ ≠ 0)
    (hu₀ : ⟪transportedPhaseCovector X m₀ (t₀, a), u₀⟫_ℝ = 0) :
    ∃ u : ℝ → Space, u t₀ = u₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u
        (Ray.amplitudeRhs (velocityJacobian v (flowLift X (t, a)))
          (transportedPhaseCovector X m₀ (t, a)) (u t)) t) ∧
      (∀ t ∈ Icc t₀ T, ⟪transportedPhaseCovector X m₀ (t, a), u t⟫_ℝ = 0) := by
  have hRay := particleFlow_ray hO hU hX hv hmap hflow hinit hSlab hm₀
  have hM : ContinuousOn (fun t => velocityJacobian v (flowLift X (t, a))) (Icc 0 T) := by
    intro t ht
    have hD := (hX.contDiffAt (hO.mem_nhds (hSlab t ht))).continuousAt
    have hta : ContinuousAt (fun s : ℝ => (s, a)) t :=
      continuousAt_id.prodMk continuousAt_const
    have hLift : ContinuousAt (fun s : ℝ => flowLift X (s, a)) t :=
      continuousAt_id.prodMk (hD.comp (f := fun s : ℝ => (s, a)) hta)
    exact (((velocityJacobian_contDiffOn hU hv).contDiffAt
      (hU.mem_nhds (hmap (hSlab t ht)))).continuousAt.comp
        (f := fun s : ℝ => flowLift X (s, a)) hLift).continuousWithinAt
  exact Ray.exists_transverse_amplitude ht₀ hM
    (fun t ht => (hRay.2 t ht).2) (fun t ht => (hRay.2 t ht).1) hu₀

include hO hU hX hv hmap hflow in
/-- Both the ray and its reciprocal size are controlled by the actual velocity
gradient on the trajectory. No separate inverse-deformation bound is assumed. -/
theorem particleFlow_ray_norm_bounds (hinit : ∀ a, X (0, a) = a)
    {T t K : ℝ} {a : Space} (hSlab : ∀ s ∈ Icc 0 T, (s, a) ∈ O)
    (hK : ∀ s ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (s, a))‖ ≤ K)
    (ht : t ∈ Icc 0 T) (m₀ : Space) :
    ‖transportedPhaseCovector X m₀ (t, a)‖ ≤ Real.exp (K * t) * ‖m₀‖ ∧
      ‖m₀‖ ≤ Real.exp (K * t) * ‖transportedPhaseCovector X m₀ (t, a)‖ := by
  have hBounds := flowJacobian_norm_bounds hO hU hX hv hmap hflow hinit hSlab hK ht
  have hXd := (hX.contDiffAt (hO.mem_nhds (hSlab t ht))).differentiableAt (by simp)
  have hdet := flowDeterminant_pos hO hU hX hv hmap hflow hinit hSlab ht
  have hF := flowJacobian_isUnit hXd hdet.ne'
  refine ⟨?_, ?_⟩
  · exact ((inverseFlowJacobian X (t, a)).adjoint.le_opNorm m₀).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [LinearIsometryEquiv.norm_map] using hBounds.2) (norm_nonneg _))
  · calc
      ‖m₀‖ = ‖(velocityJacobian X (t, a)).adjoint
          (transportedPhaseCovector X m₀ (t, a))‖ :=
        congrArg norm (transportedPhaseCovector_pullback hF m₀).symm
      _ ≤ ‖(velocityJacobian X (t, a)).adjoint‖ *
          ‖transportedPhaseCovector X m₀ (t, a)‖ :=
        (velocityJacobian X (t, a)).adjoint.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [LinearIsometryEquiv.norm_map] using hBounds.1) (norm_nonneg _)

end Flow

end ChaplyginBlowup.Acoustic
