import ChaplyginBlowup.NewtonianKernel
import ChaplyginBlowup.TestSobolev
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integration in polar coordinates gives unit flux at the origin for the fundamental solution of the Laplacian. -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Newtonian
open Helmholtz

private abbrev Sphere := Metric.sphere (0 : Space) 1
private abbrev Rad := Ioi (0 : ℝ)

private theorem unit_norm (dir : Sphere) : ‖(dir : Space)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using dir.property

private def flux (φ : ScalarTest) (x : Space) := fderiv ℝ (φ : Space → ℝ) x (field x)

private theorem field_test (φ : ScalarTest) : (fun x => ⟪field x, gradient φ x⟫) = flux φ := by
  funext x
  rw [real_inner_comm, inner_gradient_left]
  rfl

private theorem field_measurable : Measurable field :=
  ((measurable_const.div (continuous_norm.measurable.pow_const 3)).smul measurable_id)

private theorem kernel_locally_integrable (R : ℝ) :
    IntegrableOn (fun x : Space => (‖x‖^2)⁻¹) (ball 0 R) := by
  apply (integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => (r^2)⁻¹)).mpr
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 R) :=
    continuous_const.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply h.congr_fun _ measurableSet_Ioo
  intro x hx
  simp [smul_eq_mul, hx.1.ne']

theorem field_locally_integrable : LocallyIntegrable field (volume : Measure Space) := by
  intro x
  have hx : x ∈ ball (0 : Space) (‖x‖+1) := by simp [Metric.mem_ball]
  refine ⟨ball 0 (‖x‖+1), isOpen_ball.mem_nhds hx, ?_⟩
  apply ((kernel_locally_integrable (‖x‖+1)).const_mul normalization).mono' field_measurable.aestronglyMeasurable
  exact Eventually.of_forall fun y => by rw [field_norm, div_eq_mul_inv]

private theorem flux_integrable (φ : ScalarTest) : Integrable (flux φ) := by
  let D := fderiv ℝ (φ : Space → ℝ)
  have hD : Continuous D := φ.contDiff.continuous_fderiv (by simp)
  have hK : HasCompactSupport D := φ.hasCompactSupport.fderiv ℝ
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuous hD
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Space)).mp hK.isBounded
  have hsup : Function.support (flux φ) ⊆ ball 0 R := by
    intro x hx
    apply hR
    apply subset_tsupport
    intro h
    exact hx (show flux φ x = 0 by change D x (field x) = 0; rw [h]; rfl)
  apply (integrableOn_iff_integrable_of_support_subset hsup).mp
  have hmeas : Measurable (flux φ) := by
    have hc : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hc.measurable.comp (hD.measurable.prodMk field_measurable)
  refine ((kernel_locally_integrable R).const_mul (C*normalization)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  calc
    ‖flux φ x‖ ≤ ‖D x‖ * ‖field x‖ := (D x).le_opNorm (field x)
    _ ≤ C * ‖field x‖ := mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
    _ = C * normalization * (‖x‖^2)⁻¹ := by rw [field_norm]; ring

private def ray (dir : Sphere) := ContinuousLinearMap.toSpanSingleton ℝ (dir:Space)

private theorem ray_isometry (dir : Sphere) : Isometry (ray dir) := by
  apply AddMonoidHomClass.isometry_of_norm _
  intro t
  change ‖t • (dir : Space)‖ = ‖t‖
  simp [norm_smul]

theorem radial_derivative_integral_of_contDiffOne {φ : Space → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) (dir : Metric.sphere (0:Space) 1) (a : ℝ) :
    (∫ r in Ioi a, fderiv ℝ φ (r • (dir:Space)) (dir:Space)) = -φ (a • (dir:Space)) := by
  let L := ray dir
  have hcompact : HasCompactSupport (φ ∘ L) :=
    hK.comp_isClosedEmbedding (ray_isometry dir).isClosedEmbedding
  have deriv_line (r : ℝ) : deriv (φ ∘ L) r = fderiv ℝ φ (r • (dir:Space)) (dir:Space) := by
    have h := ((hφ.differentiable (by simp) (L r)).hasFDerivAt.comp r L.hasFDerivAt).hasDerivAt
    simpa [L, ray, ContinuousLinearMap.toSpanSingleton_apply] using h.deriv
  simp_rw [← deriv_line]
  exact hcompact.integral_Ioi_deriv_eq (hφ.comp L.contDiff) a

theorem radial_derivative_integral (φ : ScalarTest) (dir : Metric.sphere (0:Space) 1) (a : ℝ) :
    (∫ r in Ioi a, fderiv ℝ (φ : Space → ℝ) (r • (dir:Space)) (dir:Space)) = -φ (a • (dir:Space)) :=
  radial_derivative_integral_of_contDiffOne (φ.contDiff.of_le (by simp)) φ.hasCompactSupport dir a

theorem radial_tail (φ : ScalarTest) (dir : Metric.sphere (0:Space) 1) (a : ℝ) :
    |φ (a • (dir:Space))| ≤ ∫ r in Ioi a, ‖gradient φ (r • (dir:Space))‖ := by
  let D := fderiv ℝ (φ : Space → ℝ)
  have hc : Continuous (D ∘ ray dir) := (φ.contDiff.continuous_fderiv (by simp)).comp (ray dir).continuous
  have hK : HasCompactSupport (D ∘ ray dir) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_isClosedEmbedding (ray_isometry dir).isClosedEmbedding
  have h : IntegrableOn (fun r : ℝ => ‖D (ray dir r)‖) (Ioi a) volume :=
    (hc.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) hK).norm.integrableOn
  have hn (r : ℝ) : ‖gradient φ (r • (dir:Space))‖ = ‖D (ray dir r)‖ :=
    (InnerProductSpace.toDual ℝ Space).symm.norm_map _
  simp_rw [hn]
  calc
    _ = ‖∫ r in Ioi a, D (ray dir r) (dir:Space)‖ := by
      change |φ (a • (dir : Space))| =
        ‖∫ r in Ioi a, fderiv ℝ (φ : Space → ℝ) (r • (dir : Space)) (dir : Space)‖
      rw [radial_derivative_integral]
      simp
    _ ≤ _ := MeasureTheory.norm_integral_le_of_norm_le h (Eventually.of_forall fun r => by
      simpa [unit_norm] using (D (ray dir r)).le_opNorm (dir:Space))

private theorem polar_integral (φ : ScalarTest) (dir : Sphere) :
    (∫ r : Rad, flux φ ((r : ℝ) • (dir:Space)) ∂Measure.volumeIoiPow 2) = -normalization * φ 0 := by
  have hpt (r : ℝ) (hr : 0 < r) : r^2 * flux φ (r • (dir:Space)) =
      normalization * fderiv ℝ (φ : Space → ℝ) (r • (dir:Space)) (dir:Space) := by
    simp only [flux, field, norm_smul, Real.norm_eq_abs, abs_of_pos hr, unit_norm, mul_one,
      map_smul, smul_eq_mul]
    field_simp [hr.ne']
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r^2) • flux φ (r • (dir:Space)))]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul, hpt r hr])]
  rw [integral_const_mul, radial_derivative_integral, zero_smul]
  ring

/-- For every smooth compactly supported φ, the integral of ∇Γ · ∇φ equals −φ(0). -/
theorem fundamental_flux (φ : ScalarTest) :
    (∫ x, ⟪field x, gradient φ x⟫) = -φ 0 := by
  rw [field_test]
  let e := homeomorphUnitSphereProd Space
  let μ : Measure Space := volume
  let F (p : Sphere × Rad) := flux φ ((e.symm p).val)
  have hFE : F ∘ e = flux φ ∘ (Subtype.val : ({0}ᶜ : Set Space) → Space) := by
    funext x
    exact congrArg (fun z : ({0}ᶜ : Set Space) => flux φ z.val) (e.symm_apply_apply x)
  have hI : Integrable (flux φ ∘ (Subtype.val : ({0}ᶜ : Set Space) → Space)) (μ.comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp (flux_integrable φ).integrableOn
  have hIF : Integrable F (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space - 1))) := by
    apply (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable (F ∘ e) _
    rw [hFE]
    exact hI
  have heq : (∫ x, flux φ x ∂μ) = ∫ p, F p ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space - 1))) := by
    calc
      _ = ∫ x : ({0}ᶜ : Set Space), flux φ x ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
      _ = _ := by
        have he := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding F
        change (∫ x, (F ∘ e) x ∂_) = _ at he
        rw [hFE] at he
        exact he
  rw [show (volume : Measure Space) = μ from rfl, heq, integral_prod F hIF]
  simp only [F, e, homeomorphUnitSphereProd_symm_apply_coe, finrank_euclideanSpace_fin,
    Nat.reduceSub, polar_integral, integral_const]
  have harea : μ.toSphere.real univ = 4 * Real.pi := by
    rw [Measure.toSphere_real_apply_univ, measureReal_def]
    change _ * (volume (ball (0:Space) 1)).toReal = _
    rw [EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    norm_num [finrank_euclideanSpace_fin]
    ring
  rw [harea, smul_eq_mul, normalization]
  field_simp [Real.pi_ne_zero]

/-- The weak identity ΔΓ = δ₀ written in terms of the gradients of Γ and φ. -/
theorem fundamental_solution (φ : ScalarTest) :
    Integrable (fun x => ⟪gradient potential x, gradient φ x⟫) ∧
    (∫ x, ⟪gradient potential x, gradient φ x⟫) = -φ 0 := by
  have he : (fun x => ⟪gradient potential x, gradient φ x⟫) =ᵐ[volume]
      fun x => ⟪field x, gradient φ x⟫ :=
    (volume.ae_ne (0:Space)).mono fun x hx =>
      congrArg (fun v : Space => ⟪v, gradient φ x⟫) (gradient_eq_field hx)
  exact ⟨(flux_integrable φ).congr (field_test φ ▸ he.symm),
    (integral_congr_ae he).trans (fundamental_flux φ)⟩

end ChaplyginBlowup.Newtonian
