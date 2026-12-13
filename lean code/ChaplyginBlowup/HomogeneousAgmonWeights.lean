import ChaplyginBlowup.HarmonicScaling
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The exact \(L^2\) costs of the two radial weights in the
three-dimensional Fourier proof of the homogeneous Agmon estimate. -/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Sobolev

local notation "μ" => (volume : Measure Space)

def agmonSphereCost : ℝ := 3*Measure.real μ (ball (0:Space) 1)

theorem agmonSphereCost_nonneg : 0 ≤ agmonSphereCost := by
  exact mul_nonneg (by norm_num) measureReal_nonneg

def agmonLowWeight (R : ℝ) (ξ : Space) : ℝ := ((Iio R).indicator Inv.inv) ‖ξ‖

def agmonHighWeight (R : ℝ) (ξ : Space) : ℝ :=
  ((Ici R).indicator (fun y : ℝ => (y^2)⁻¹)) ‖ξ‖

private theorem radialWeight_sq {a F : ℝ → ℝ} (ha : Measurable a)
    (hF : IntegrableOn F (Ioi (0:ℝ)))
    (hEq : EqOn (fun y : ℝ => y^2*(a y)^2) F (Ioi 0)) :
    MemLp (fun ξ : Space => a ‖ξ‖) 2 μ ∧
      (lpNorm (fun ξ : Space => a ‖ξ‖) 2 μ)^2 =
        agmonSphereCost*(∫ y in Ioi (0:ℝ),F y) := by
  have hf : Integrable (fun ξ : Space => (a ‖ξ‖)^2) μ := by
    apply (integrable_fun_norm_addHaar μ (f := fun y => (a y)^2)).mpr
    simpa only [finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul] using
      (hF.congr_fun hEq.symm measurableSet_Ioi)
  have hm : MemLp (fun ξ : Space => a ‖ξ‖) 2 μ :=
    (memLp_two_iff_integrable_sq (ha.comp continuous_norm.measurable).aestronglyMeasurable).mpr hf
  refine ⟨hm,?_⟩
  rw [LocalHarmonic.lpNorm_sq_eq_integral_sq _ hm,integral_fun_norm_addHaar μ (fun y => (a y)^2)]
  simp only [finrank_euclideanSpace_fin,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul,agmonSphereCost,
    Nat.cast_ofNat]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq]
  ring

set_option maxHeartbeats 4500000 in
theorem agmonLowWeight_l2 {R : ℝ} (hR : 0 < R) :
    MemLp (agmonLowWeight R) 2 μ ∧
      (lpNorm (agmonLowWeight R) 2 μ)^2 = agmonSphereCost*R := by
  let F := (Ioo (0:ℝ) R).indicator (fun _ => (1:ℝ))
  have hI : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 R) :=
    continuous_const.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hF : IntegrableOn F (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr hI).integrableOn
  have hEq : EqOn (fun y : ℝ => y^2*(((Iio R).indicator Inv.inv) y)^2) F (Ioi 0) := by
    intro y hy
    have hy' : 0 < y := hy
    change y^2*(((Iio R).indicator Inv.inv) y)^2 =
      (Ioo (0:ℝ) R).indicator (fun _ => (1:ℝ)) y
    by_cases h : y < R
    · rw [indicator_of_mem (show y ∈ Iio R from h), indicator_of_mem (show y ∈ Ioo 0 R from ⟨hy',h⟩)]
      field_simp [hy'.ne']
    · rw [indicator_of_notMem (show y ∉ Iio R from h),
        indicator_of_notMem (show y ∉ Ioo 0 R from fun hy => h hy.2)]
      ring
  obtain ⟨hMem,hSize⟩ := radialWeight_sq (a := (Iio R).indicator Inv.inv)
    (measurable_inv.indicator measurableSet_Iio) hF hEq
  refine ⟨hMem,?_⟩
  unfold agmonLowWeight
  rw [hSize]
  have hIntegral : (∫ y in Ioi (0:ℝ),F y) = R := by
    dsimp only [F]
    rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self,integral_const,
      measureReal_restrict_apply_univ,Real.volume_real_Ioo_of_le hR.le,sub_zero,smul_eq_mul,mul_one]
  rw [hIntegral]

set_option maxHeartbeats 4900000 in
theorem agmonHighWeight_l2 {R : ℝ} (hR : 0 < R) :
    MemLp (agmonHighWeight R) 2 μ ∧
      (lpNorm (agmonHighWeight R) 2 μ)^2 = agmonSphereCost*R⁻¹ := by
  let F := (Ici R).indicator (fun y : ℝ => y ^ (-2:ℝ))
  have hI : IntegrableOn (fun y : ℝ => y ^ (-2:ℝ)) (Ici R) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hR).congr_set_ae
      (Ioi_ae_eq_Ici : Ioi R =ᵐ[(volume : Measure ℝ)] Ici R).symm
  have hF : IntegrableOn F (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ici).mpr hI).integrableOn
  have hSub : Ici R ⊆ Ioi (0:ℝ) := fun _ hy => hR.trans_le hy
  have hEq : EqOn (fun y : ℝ => y^2*(((Ici R).indicator (fun r : ℝ => (r^2)⁻¹)) y)^2) F (Ioi 0) := by
    intro y hy
    have hy' : 0 < y := hy
    change y^2*(((Ici R).indicator (fun r : ℝ => (r^2)⁻¹)) y)^2 =
      (Ici R).indicator (fun r : ℝ => r ^ (-2:ℝ)) y
    by_cases h : R ≤ y
    · rw [indicator_of_mem (show y ∈ Ici R from h), indicator_of_mem (show y ∈ Ici R from h)]
      rw [show y^(-2:ℝ) = (y^2)⁻¹ by rw [Real.rpow_neg hy'.le]; norm_num]
      field_simp [hy'.ne']
    · rw [indicator_of_notMem (show y ∉ Ici R from h), indicator_of_notMem (show y ∉ Ici R from h)]
      ring
  obtain ⟨hMem,hSize⟩ := radialWeight_sq (a := (Ici R).indicator (fun y : ℝ => (y^2)⁻¹))
    ((measurable_id.pow_const 2).inv.indicator measurableSet_Ici) hF hEq
  refine ⟨hMem,?_⟩
  unfold agmonHighWeight
  rw [hSize]
  have hIntegral : (∫ y in Ioi (0:ℝ),F y) = R⁻¹ := by
    dsimp only [F]
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr hSub,integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hR]
    norm_num [Real.rpow_neg_one]
  rw [hIntegral]

end ChaplyginBlowup.Sobolev
