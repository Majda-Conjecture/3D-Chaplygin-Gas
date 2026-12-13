import ChaplyginBlowup.RayFromParticleFlow

/-! The activation covector and its label error for the same particle flow.
The neighboring-label estimate uses only the first label derivative of the
actual inverse differential, as in Lemma 6.1. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- Normalize the pullback of the prescribed physical normal at activation. -/
def particleFlowActivationCovector (X : SpaceTime → Space) (z₀ : SpaceTime)
    (n : Space) : Space :=
  ‖(velocityJacobian X z₀).adjoint n‖⁻¹ • (velocityJacobian X z₀).adjoint n

private theorem inverseFlowJacobian_adjoint_forward {X : SpaceTime → Space}
    {z : SpaceTime} (hF : IsUnit (velocityJacobian X z)) (n : Space) :
    (inverseFlowJacobian X z).adjoint ((velocityJacobian X z).adjoint n) = n := by
  have h := congrArg (fun A : Space →L[ℝ] Space => A.adjoint n)
    (Ring.mul_inverse_cancel _ hF)
  rw [mul_def, adjoint_comp, comp_apply, adjoint_one] at h
  exact h

theorem particleFlowActivationCovector_norm {X : SpaceTime → Space} {z₀ : SpaceTime}
    (hF : IsUnit (velocityJacobian X z₀)) {n : Space} (hn : n ≠ 0) :
    ‖particleFlowActivationCovector X z₀ n‖ = 1 := by
  have hN : (velocityJacobian X z₀).adjoint n ≠ 0 := by
    intro hzero
    have h := inverseFlowJacobian_adjoint_forward hF n
    rw [hzero, map_zero] at h
    exact hn h.symm
  rw [particleFlowActivationCovector, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN)]

/-- The actual ray has exactly the requested direction at the activation point. -/
theorem transportedPhaseCovector_activation {X : SpaceTime → Space} {z₀ : SpaceTime}
    (hF : IsUnit (velocityJacobian X z₀)) (n : Space) :
    transportedPhaseCovector X (particleFlowActivationCovector X z₀ n) z₀ =
      ‖(velocityJacobian X z₀).adjoint n‖⁻¹ • n := by
  rw [transportedPhaseCovector, particleFlowActivationCovector, map_smul,
    inverseFlowJacobian_adjoint_forward hF n]

theorem particleFlowActivation_ray_difference_le {X : SpaceTime → Space}
    {z₀ z : SpaceTime} (hF : IsUnit (velocityJacobian X z₀))
    {n : Space} (hn : n ≠ 0) :
    ‖transportedPhaseCovector X (particleFlowActivationCovector X z₀ n) z -
        ‖(velocityJacobian X z₀).adjoint n‖⁻¹ • n‖ ≤
      ‖inverseFlowJacobian X z - inverseFlowJacobian X z₀‖ := by
  have h := Ray.inverse_transpose_ray_difference_le (inverseFlowJacobian X z)
    (inverseFlowJacobian X z₀) (particleFlowActivationCovector X z₀ n)
    (particleFlowActivationCovector_norm hF hn)
  change ‖transportedPhaseCovector X (particleFlowActivationCovector X z₀ n) z -
    transportedPhaseCovector X (particleFlowActivationCovector X z₀ n) z₀‖ ≤ _ at h
  rwa [transportedPhaseCovector_activation hF n] at h

/-- The label error is linear in the support radius and uses the actual
inverse-flow derivative bound. Smooth invertibility is supplied by the flow. -/
theorem particleFlowActivation_label_error {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U) {X v : SpaceTime → Space}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a)
    {T t₀ ℓ L : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (hℓ : 0 ≤ ℓ)
    (hSlab : ∀ a ∈ Metric.closedBall (0 : Space) ℓ, ∀ t ∈ Icc 0 T, (t, a) ∈ O)
    (hBound : ∀ a ∈ Metric.closedBall (0 : Space) ℓ,
      ‖fderiv ℝ (fun b => inverseFlowJacobian X (t₀, b)) a‖ ≤ L)
    {a n : Space} (ha : ‖a‖ ≤ ℓ) (hn : n ≠ 0) :
    ‖transportedPhaseCovector X (particleFlowActivationCovector X (t₀, 0) n) (t₀, a) -
        ‖(velocityJacobian X (t₀, 0)).adjoint n‖⁻¹ • n‖ ≤ L * ‖a‖ := by
  have hzero : (0 : Space) ∈ Metric.closedBall (0 : Space) ℓ :=
    Metric.mem_closedBall_self hℓ
  have hF (b : Space) (hb : b ∈ Metric.closedBall (0 : Space) ℓ) :
      IsUnit (velocityJacobian X (t₀, b)) := by
    have hXd := (hX.contDiffAt (hO.mem_nhds (hSlab b hb t₀ ht₀))).differentiableAt (by simp)
    exact flowJacobian_isUnit hXd
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit (hSlab b hb) ht₀).ne'
  have hDiff (b : Space) (hb : b ∈ Metric.closedBall (0 : Space) ℓ) :
      DifferentiableAt ℝ (fun x => inverseFlowJacobian X (t₀, x)) b := by
    obtain ⟨u, hu⟩ := hF b hb
    have hInv := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).differentiableAt
    rw [hu] at hInv
    have hJ := ((velocityJacobian_contDiffOn hO hX).contDiffAt
      (hO.mem_nhds (hSlab b hb t₀ ht₀))).differentiableAt (by simp)
    have hSlice : DifferentiableAt ℝ (fun x => velocityJacobian X (t₀, x)) b :=
      hJ.comp b (hasFDerivAt_prodMk_right t₀ b).differentiableAt
    exact hInv.comp b hSlice
  have ha' : a ∈ Metric.closedBall (0 : Space) ℓ := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have hLip := (convex_closedBall (0 : Space) ℓ).norm_image_sub_le_of_norm_fderiv_le
    hDiff hBound hzero ha'
  exact (particleFlowActivation_ray_difference_le (z := (t₀, a)) (hF 0 hzero) hn).trans
    (by simpa only [sub_zero] using hLip)

end ChaplyginBlowup.Acoustic
