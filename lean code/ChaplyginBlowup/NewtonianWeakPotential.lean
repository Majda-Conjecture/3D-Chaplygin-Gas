import ChaplyginBlowup.NewtonianConvolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The weak first derivative of the Newtonian potential on all of ℝ³, including the origin. -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology

namespace ChaplyginBlowup.Newtonian
open Helmholtz

theorem potential_locally_integrable : LocallyIntegrable potential (volume : Measure Space) := by
  intro x
  let R := ‖x‖+1
  have hx : x ∈ ball (0:Space) R := by simp [Metric.mem_ball, R]
  refine ⟨ball 0 R, isOpen_ball.mem_nhds hx, ?_⟩
  apply (integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => -normalization * r⁻¹)).mpr
  have h : IntegrableOn (fun r : ℝ => -normalization*r) (Ioo 0 R) :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  apply h.congr_fun _ measurableSet_Ioo
  intro r hr
  simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
  field_simp [hr.1.ne']

private def softRadius (δ : ℝ) (x : Space) := Real.sqrt (‖x‖^2+δ)
private def soft (δ : ℝ) (x : Space) := -normalization * (softRadius δ x)⁻¹
private def softField (δ : ℝ) (x : Space) := (normalization / (softRadius δ x)^3) • x

private theorem softRadius_pos {δ : ℝ} (hδ : 0 < δ) (x : Space) : 0 < softRadius δ x :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ)

private theorem softRadius_ge {δ : ℝ} (hδ : 0 < δ) (x : Space) : ‖x‖ ≤ softRadius δ x :=
  (Real.le_sqrt (norm_nonneg _) (add_nonneg (sq_nonneg _) hδ.le)).mpr (le_add_of_nonneg_right hδ.le)

private theorem softRadius_cont (δ : ℝ) : Continuous (softRadius δ) :=
  Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)

private theorem softField_cont {δ : ℝ} (hδ : 0 < δ) : Continuous (softField δ) :=
  (continuous_const.div ((softRadius_cont δ).pow 3) (fun x => pow_ne_zero _ (softRadius_pos hδ x).ne')).smul continuous_id

private theorem soft_gradient {δ : ℝ} (hδ : 0 < δ) (x : Space) :
    HasGradientAt (soft δ) (softField δ x) x := by
  have ht := add_pos_of_nonneg_of_pos (sq_nonneg ‖x‖) hδ
  have hr := softRadius_pos hδ x
  have hd := (Real.hasDerivAt_sqrt ht.ne').comp_hasFDerivAt x
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const δ)
  have hf := ((hasDerivAt_inv hr.ne').const_mul (-normalization)).comp_hasFDerivAt x hd
  apply hasGradientAt_iff_hasFDerivAt.mpr
  apply hf.congr_fderiv
  ext y
  simp [softField, softRadius, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  field_simp [show Real.sqrt (‖x‖^2+δ) ≠ 0 from hr.ne']

private theorem soft_norm_le {δ : ℝ} (hδ : 0 < δ) {x : Space} (hx : x ≠ 0) :
    ‖soft δ x‖ ≤ ‖potential x‖ := by
  have hr := softRadius_pos hδ x
  simp only [soft, potential, norm_mul, norm_neg, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg hr.le, abs_of_nonneg (norm_nonneg x)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (norm_pos_iff.mpr hx) (softRadius_ge hδ x)) (abs_nonneg _)

private theorem softField_norm_le {δ : ℝ} (hδ : 0 < δ) (x : Space) :
    ‖softField δ x‖ ≤ ‖field x‖ := by
  by_cases hx : x = 0
  · simp [hx, softField, field]
  have hr := softRadius_pos hδ x
  have hnorm := norm_pos_iff.mpr hx
  simp only [softField, field, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg normalization_pos.le (pow_nonneg hr.le 3)),
    abs_of_nonneg (div_nonneg normalization_pos.le (pow_nonneg hnorm.le 3))]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left normalization_pos.le
    (pow_pos hnorm 3) (pow_le_pow_left₀ hnorm.le (softRadius_ge hδ x) 3)) hnorm.le

private def delta (n : ℕ) := 1/((n:ℝ)+1)
private theorem delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity

private theorem softRadius_lim (x : Space) :
    Tendsto (fun n => softRadius (delta n) x) atTop (𝓝 ‖x‖) := by
  have h := (tendsto_const_nhds (x := ‖x‖^2)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [softRadius, delta, add_zero, Real.sqrt_sq (norm_nonneg x)] using h.sqrt

private theorem soft_lim {x : Space} (hx : x ≠ 0) :
    Tendsto (fun n => soft (delta n) x) atTop (𝓝 (potential x)) :=
  tendsto_const_nhds.mul ((softRadius_lim x).inv₀ (norm_ne_zero_iff.mpr hx))

private theorem softField_lim {x : Space} (hx : x ≠ 0) :
    Tendsto (fun n => softField (delta n) x) atTop (𝓝 (field x)) :=
  (tendsto_const_nhds.div ((softRadius_lim x).pow 3) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).smul tendsto_const_nhds

private theorem soft_integration_by_parts (φ : ScalarTest) (e : Space) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, soft δ x * fderiv ℝ (φ : Space → ℝ) x e) = - ∫ x, ⟪softField δ x,e⟫ * φ x := by
  let dφ := fun x : Space => fderiv ℝ (φ : Space → ℝ) x e
  have hc : Continuous dφ := (φ.contDiff.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hk : HasCompactSupport dφ := φ.hasCompactSupport.fderiv_apply ℝ e
  have hs : Differentiable ℝ (soft δ) := fun x => (soft_gradient hδ x).differentiableAt
  have hg : ∀ x, fderiv ℝ (soft δ) x e = ⟪softField δ x,e⟫ := fun x => by
    rw [← inner_gradient_left, (soft_gradient hδ x).gradient]
  simp_rw [← hg]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · simp_rw [hg]
    exact (((softField_cont hδ).inner continuous_const).mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  · exact (hs.continuous.mul hc).integrable_of_hasCompactSupport hk.mul_left
  · exact (hs.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  · exact fun x _ => hs x
  · exact fun x _ => φ.contDiff.differentiable (by simp) x

/-- Testing in any direction e against φ identifies the weak derivative of the potential with the corresponding component of the radial vector field. -/
theorem weak_first_derivative (φ : ScalarTest) (e : Space) :
    (∫ x, potential x * fderiv ℝ (φ : Space → ℝ) x e) = - ∫ x, ⟪field x,e⟫ * φ x := by
  let dφ := fun x : Space => fderiv ℝ (φ : Space → ℝ) x e
  have hc : Continuous dφ := (φ.contDiff.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  have hk : HasCompactSupport dφ := φ.hasCompactSupport.fderiv_apply ℝ e
  have hL : Integrable (fun x => potential x * dφ x) :=
    potential_locally_integrable.integrable_smul_right_of_hasCompactSupport hc hk
  have hR : Integrable (fun x => φ x • field x) :=
    field_locally_integrable.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have left : Tendsto (fun n : ℕ => ∫ x, soft (delta n) x * dφ x) atTop
      (𝓝 (∫ x, potential x * dφ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖potential x * dφ x‖)
    · intro n
      have hs : Differentiable ℝ (soft (delta n)) := fun x => (soft_gradient (delta_pos n) x).differentiableAt
      exact (hs.continuous.mul hc).aestronglyMeasurable
    · exact hL.norm
    · intro n
      filter_upwards [volume.ae_ne (0:Space)] with x hx
      simpa only [norm_mul] using mul_le_mul_of_nonneg_right (soft_norm_le (delta_pos n) hx) (norm_nonneg (dφ x))
    · filter_upwards [volume.ae_ne (0:Space)] with x hx
      exact (soft_lim hx).mul tendsto_const_nhds
  have right : Tendsto (fun n : ℕ => ∫ x, ⟪softField (delta n) x,e⟫ * φ x) atTop
      (𝓝 (∫ x, ⟪field x,e⟫ * φ x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x • field x‖ * ‖e‖)
    · exact fun n => (((softField_cont (delta_pos n)).inner continuous_const).mul φ.continuous).aestronglyMeasurable
    · exact hR.norm.mul_const _
    · intro n
      filter_upwards with x
      rw [norm_mul, norm_smul]
      calc
        _ ≤ (‖softField (delta n) x‖*‖e‖) * ‖φ x‖ := by gcongr; apply norm_inner_le_norm
        _ ≤ (‖field x‖*‖e‖) * ‖φ x‖ := by gcongr; apply softField_norm_le (delta_pos n)
        _ = _ := by ac_rfl
    · filter_upwards [volume.ae_ne (0:Space)] with x hx
      exact ((softField_lim hx).inner tendsto_const_nhds).mul tendsto_const_nhds
  apply tendsto_nhds_unique left
  exact right.neg.congr (fun n => (soft_integration_by_parts φ e (delta_pos n)).symm)

end ChaplyginBlowup.Newtonian
