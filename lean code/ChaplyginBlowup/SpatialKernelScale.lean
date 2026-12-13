import ChaplyginBlowup.SpatialTranslationAverage
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The first derivative of the spatial kernel has a scale-independent first moment. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

private def unitSpatialBump : ContDiffBump (0 : Space) := ⟨1,2,zero_lt_one,one_lt_two⟩

private def spatialBumpMass : ℝ := ∫ y : Space, unitSpatialBump y

private theorem spatialBumpMass_pos : 0 < spatialBumpMass := unitSpatialBump.integral_pos

private abbrev dim := Module.finrank ℝ Space

private def coreRadius (n : ℕ) := Acoustic.smoothingRadius n / 2

private theorem coreRadius_pos (n : ℕ) : 0 < coreRadius n := half_pos (Acoustic.smoothingRadius_pos n)

private theorem spatialBump_scale (n : ℕ) (x : Space) :
    spatialSmoothingBump n x = unitSpatialBump ((coreRadius n)⁻¹ • x) := by
  have hratio : Acoustic.smoothingRadius n / coreRadius n = 2 := by
    unfold coreRadius
    field_simp [(Acoustic.smoothingRadius_pos n).ne']
  rw [(spatialSmoothingBump n).apply,unitSpatialBump.apply]
  change (someContDiffBumpBase Space).toFun (Acoustic.smoothingRadius n / coreRadius n)
      ((coreRadius n)⁻¹ • (x - 0)) = _
  simp only [sub_zero,hratio,unitSpatialBump,div_one,inv_one,one_smul]

private theorem spatialKernel_value_eq (n : ℕ) :
    spatialSmoothingKernel n = fun x =>
      ((coreRadius n)^dim * spatialBumpMass)⁻¹ * unitSpatialBump ((coreRadius n)⁻¹ • x) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume (unitSpatialBump : Space → ℝ)
    (R := coreRadius n) (hR := (coreRadius_pos n).le)
  funext x
  rw [spatialSmoothingKernel,ContDiffBump.normed_def]
  simp_rw [spatialBump_scale,h,div_eq_mul_inv,spatialBumpMass,smul_eq_mul,mul_comm]

private theorem spatialKernel_derivative_eq (n : ℕ) (x e : Space) :
    fderiv ℝ (spatialSmoothingKernel n) x e =
      ((coreRadius n)^dim * spatialBumpMass)⁻¹ *
        ((coreRadius n)⁻¹ * fderiv ℝ (unitSpatialBump : Space → ℝ) ((coreRadius n)⁻¹ • x) e) := by
  let L := (coreRadius n)⁻¹ • ContinuousLinearMap.id ℝ Space
  have hU : ContDiff ℝ 1 (unitSpatialBump : Space → ℝ) := unitSpatialBump.contDiff
  have hF := (hU.differentiable (by simp) (L x)).hasFDerivAt
  have h := (hF.comp x L.hasFDerivAt).const_smul (((coreRadius n)^dim * spatialBumpMass)⁻¹)
  change HasFDerivAt (fun x => ((coreRadius n)^dim * spatialBumpMass)⁻¹ *
    unitSpatialBump ((coreRadius n)⁻¹ • x)) _ x at h
  rw [spatialKernel_value_eq,h.fderiv]
  simp only [comp_apply,smul_apply,L,id_apply,map_smul,smul_eq_mul]

set_option maxHeartbeats 2200000 in
theorem spatialKernel_derivative_first_moment (e : Space) (n : ℕ) :
    (∫ x : Space, ‖fderiv ℝ (spatialSmoothingKernel n) x e‖ * ‖x‖) =
      spatialBumpMass⁻¹ *
        (∫ z : Space, ‖fderiv ℝ (unitSpatialBump : Space → ℝ) z e‖ * ‖z‖) := by
  let r := coreRadius n
  let J := (r^dim * spatialBumpMass)⁻¹
  let a (z : Space) := ‖fderiv ℝ (unitSpatialBump : Space → ℝ) z e‖ * ‖z‖
  have hr : 0 < r := coreRadius_pos n
  have hJ : 0 ≤ J := inv_nonneg.mpr (mul_nonneg (pow_nonneg hr.le _) spatialBumpMass_pos.le)
  have hScale (x : Space) :
      ‖fderiv ℝ (spatialSmoothingKernel n) x e‖ * ‖x‖ = J * a (r⁻¹ • x) := by
    rw [spatialKernel_derivative_eq]
    change ‖J * (r⁻¹ * fderiv ℝ (unitSpatialBump : Space → ℝ) (r⁻¹ • x) e)‖ * ‖x‖ =
      J * (‖fderiv ℝ (unitSpatialBump : Space → ℝ) (r⁻¹ • x) e‖ * ‖r⁻¹ • x‖)
    rw [norm_mul,norm_mul,norm_smul,Real.norm_of_nonneg hJ]
    ring
  simp_rw [hScale]
  rw [integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume a (R := r) (hR := hr.le),smul_eq_mul]
  dsimp only [J,a]
  field_simp [hr.ne',spatialBumpMass_pos.ne']


/-- Uniform control in all regularisation scales, with the derivative
taken in the chosen physical spatial direction. -/
theorem exists_spatialKernel_derivative_moment_bound (e : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∫ x : Space, ‖fderiv ℝ (spatialSmoothingKernel n) x e‖ * ‖x‖) ≤ C := by
  let C := ∫ x : Space, ‖fderiv ℝ (spatialSmoothingKernel 0) x e‖ * ‖x‖
  refine ⟨C,integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _),?_⟩
  intro n
  exact ((spatialKernel_derivative_first_moment e n).trans (spatialKernel_derivative_first_moment e 0).symm).le

end ChaplyginBlowup
