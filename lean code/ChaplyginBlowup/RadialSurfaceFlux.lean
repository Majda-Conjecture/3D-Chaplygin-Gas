import ChaplyginBlowup.RadialWeight
import ChaplyginBlowup.SphericalShell
import ChaplyginBlowup.NewtonianPoisson

/-! Compute the distributional Laplacian of the truncated Newtonian potential on smooth compactly supported test functions to identify the surface term. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace Topology Laplacian
namespace ChaplyginBlowup.Acoustic
open Helmholtz

private abbrev UnitSphere := Metric.sphere (0 : Space) 1
private abbrev PositiveRadius := Ioi (0 : ℝ)

theorem signed_surface_integral {f : Space → ℝ} (hf : StronglyMeasurable f) (r : ℝ) :
    (∫ x, f x ∂surfaceMeasure r) =
      r^2 * ∫ ω : UnitSphere, f (r • (ω : Space)) ∂(volume : Measure Space).toSphere := by
  have hm : Measurable (fun ω : UnitSphere => r • (ω : Space)) :=
    ((continuous_const_smul r).comp continuous_subtype_val).measurable
  rw [surfaceMeasure,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg r),
    integral_map_of_stronglyMeasurable hm hf,smul_eq_mul]

private theorem signed_polar {f : Space → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∫ ω : UnitSphere, ∫ r : PositiveRadius, f ((r : ℝ) • (ω : Space))
      ∂Measure.volumeIoiPow 2 ∂(volume : Measure Space).toSphere := by
  let e := homeomorphUnitSphereProd Space
  let μ : Measure Space := volume
  let F (p : UnitSphere × PositiveRadius) := f (e.symm p).val
  have hFE : F ∘ e = f ∘ (Subtype.val : ({0}ᶜ : Set Space) → Space) := by
    funext x
    exact congrArg (fun z : ({0}ᶜ : Set Space) => f z.val) (e.symm_apply_apply x)
  have hI : Integrable (f ∘ (Subtype.val : ({0}ᶜ : Set Space) → Space)) (μ.comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hIF : Integrable F (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space - 1))) := by
    apply (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable (F ∘ e) _
    rwa [hFE]
  calc
    (∫ x, f x ∂μ) = ∫ x : ({0}ᶜ : Set Space), f x.val ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p, F p ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ Space - 1)) := by
      have he := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp e.measurableEmbedding F
      change (∫ x, (F ∘ e) x ∂_) = _ at he
      rw [hFE] at he
      exact he
    _ = _ := by
      rw [integral_prod _ hIF]
      simp only [F,e,homeomorphUnitSphereProd_symm_apply_coe,finrank_euclideanSpace_fin,Nat.reduceSub]
      rfl

theorem radialWeight_flux_integrable_of_contDiffOne {R : ℝ} (hR : 0 < R)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) :
    Integrable (fun x => ⟪weightGradient R x,gradient φ x⟫) volume := by
  let L := (InnerProductSpace.toDual ℝ Space).symm
  have hc : Continuous (gradient φ) := L.continuous.comp (hφ.continuous_fderiv (by simp))
  have hk : HasCompactSupport (gradient φ) :=
    (hK.fderiv ℝ).comp_left (g := L) (map_zero L)
  apply ((hc.integrable_of_hasCompactSupport (μ := volume) hk).norm.const_mul (R^2)⁻¹).mono'
    ((weightGradient_measurable R).aestronglyMeasurable.inner (𝕜 := ℝ) hc.aestronglyMeasurable)
  filter_upwards with x
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right (weightGradient_bound hR x) (norm_nonneg _))

private theorem ray_flux {R : ℝ} (hR : 0 < R) {φ : Space → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) (ω : UnitSphere) :
    (∫ r : PositiveRadius, ⟪weightGradient R ((r : ℝ) • (ω : Space)),
      gradient φ ((r : ℝ) • (ω : Space))⟫ ∂Measure.volumeIoiPow 2) = φ (R • (ω : Space)) := by
  let D (r : ℝ) := fderiv ℝ (φ : Space → ℝ) (r • (ω : Space)) (ω : Space)
  let g (r : ℝ) := ⟪weightGradient R (r • (ω : Space)),gradient φ (r • (ω : Space))⟫
  have hω : ‖(ω : Space)‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using ω.property
  have hpt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r^2*g r = (Ioi R).indicator (fun s => -D s) r := by
    change 0 < r at hr
    have hn : ‖r • (ω : Space)‖ = r := by rw [norm_smul,Real.norm_of_nonneg hr.le,hω,mul_one]
    by_cases h : R < r
    · rw [indicator_of_mem (show r ∈ Ioi R from h)]
      simp only [g,weightGradient,hn,if_pos h,real_inner_smul_left]
      rw [real_inner_comm,inner_gradient_left]
      dsimp only [D]
      field_simp [hr.ne']
    · simp [g,weightGradient,hn,h]
  change (∫ r : PositiveRadius, g r ∂Measure.volumeIoiPow 2) = _
  rw [Measure.volumeIoiPow]
  simp only [ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const _).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r^2) • g r)]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun r hr => by
    rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg r),smul_eq_mul,hpt r hr])]
  rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
    integral_neg,Newtonian.radial_derivative_integral_of_contDiffOne hφ hK,neg_neg]

/-- The exact boundary term, obtained by integrating the signed radial derivative along each ray. -/
theorem radialWeight_flux_of_contDiffOne {R : ℝ} (hR : 0 < R)
    {φ : Space → ℝ} (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) :
    (∫ x, ⟪weightGradient R x,gradient φ x⟫) =
      (R^2)⁻¹ * ∫ x, φ x ∂surfaceMeasure R := by
  rw [signed_polar (radialWeight_flux_integrable_of_contDiffOne hR hφ hK),signed_surface_integral hφ.continuous.stronglyMeasurable]
  simp_rw [ray_flux hR hφ hK]
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hR.ne'),one_mul]

theorem component_mul_integrable {R : ℝ} (hR : 0 < R)
    {φ : Space → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ) (e : Space) :
    Integrable (fun x => ⟪weightGradient R x,e⟫ * φ x) volume := by
  apply (((hφ.integrable_of_hasCompactSupport (μ := volume) hK).norm).const_mul
    ((R^2)⁻¹ * ‖e‖)).mono'
      (((weightGradient_measurable R).aestronglyMeasurable.inner (𝕜 := ℝ) aestronglyMeasurable_const).mul
        hφ.aestronglyMeasurable)
  filter_upwards with x
  change ‖⟪weightGradient R x,e⟫ * φ x‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
    (mul_le_mul_of_nonneg_right (weightGradient_bound hR x) (norm_nonneg _))) (norm_nonneg _)

theorem radialWeight_flux_integrable {R : ℝ} (hR : 0 < R) (φ : ScalarTest) :
    Integrable (fun x => ⟪weightGradient R x,gradient φ x⟫) volume :=
  radialWeight_flux_integrable_of_contDiffOne hR (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

theorem radialWeight_flux {R : ℝ} (hR : 0 < R) (φ : ScalarTest) :
    (∫ x, ⟪weightGradient R x,gradient φ x⟫) =
      (R^2)⁻¹ * ∫ x, φ x ∂surfaceMeasure R :=
  radialWeight_flux_of_contDiffOne hR (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

theorem component_test_integrable {R : ℝ} (hR : 0 < R) (φ : ScalarTest) (e : Space) :
    Integrable (fun x => ⟪weightGradient R x,e⟫ * φ x) volume :=
  component_mul_integrable hR φ.continuous φ.hasCompactSupport e

/-- Distributional identity −Δ(1/max(|x|,R)) = R⁻² dS on the sphere of radius R.
Here Δ acts on the actual test function before integration against the continuous weight. -/
theorem radialWeight_neg_laplacian {R : ℝ} (hR : 0 < R) (φ : ScalarTest) :
    -(∫ x, radialWeight R x * Δ (φ : Space → ℝ) x) =
      (R^2)⁻¹ * ∫ x, φ x ∂surfaceMeasure R := by
  let A (i : Fin 3) (x : Space) := radialWeight R x *
    fderiv ℝ (Newtonian.coordinateTest φ i : Space → ℝ) x (axis i)
  let B (i : Fin 3) (x : Space) := ⟪weightGradient R x, axis i⟫ * Newtonian.coordinateTest φ i x
  have hA (i : Fin 3) : Integrable (A i) volume := by
    let t := Newtonian.coordinateTest (Newtonian.coordinateTest φ i) i
    exact ((radialWeight_lipschitz hR).continuous.mul t.continuous).integrable_of_hasCompactSupport
      t.hasCompactSupport.mul_left
  have hB (i : Fin 3) : Integrable (B i) volume :=
    component_test_integrable hR (Newtonian.coordinateTest φ i) (axis i)
  have hs (x : Space) : radialWeight R x * Δ (φ : Space → ℝ) x = ∑ i, A i x := by
    rw [Newtonian.laplacian_eq_coordinate_sum _ φ.contDiff,Finset.mul_sum]
    rfl
  have ht (x : Space) : (∑ i, B i x) = ⟪weightGradient R x,gradient φ x⟫ := by
    conv_rhs => rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change ⟪weightGradient R x,axis i⟫ * Newtonian.coordinateTest φ i x =
      gradient φ x i * weightGradient R x i
    rw [Newtonian.inner_axis,Newtonian.coord_eq_grad,mul_comm]
  calc
    _ = -(∑ i, ∫ x, A i x) := by simp_rw [hs]; rw [integral_finsetSum _ (fun i _ => hA i)]
    _ = ∑ i, ∫ x, B i x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        (radialWeight_weak_derivative hR (Newtonian.coordinateTest φ i) (axis i)).symm
    _ = ∫ x, ⟪weightGradient R x,gradient φ x⟫ := by
      rw [← integral_finsetSum _ (fun i _ => hB i)]
      simp only [ht]
    _ = _ := radialWeight_flux hR φ

end ChaplyginBlowup.Acoustic
