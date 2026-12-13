import ChaplyginBlowup.SpaceTimeApproximation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The product ‖y‖ ‖Dκₙ(y)d‖ is bounded by C ‖d‖ times a wider mollifier of unit mass, with C independent of the radius. -/
noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

def doubleRadiusBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : SpaceTime) :=
  ⟨r,2*r,hr,by linarith⟩
def widerBump (n : ℕ) := doubleRadiusBump (smoothingRadius n) (smoothingRadius_pos n)

private def base : ContDiffBump (0 : SpaceTime) := doubleRadiusBump 1 zero_lt_one
private def dimension := Module.finrank ℝ SpaceTime
private def mass : ℝ := ∫ x, base x
private theorem mass_pos : 0 < mass := base.integral_pos

private theorem bump_raw_scale (φ : ContDiffBump (0 : SpaceTime)) (h : φ.rOut = 2*φ.rIn) (x : SpaceTime) :
    φ x = base (φ.rIn⁻¹ • x) := by
  rw [φ.apply,base.apply]
  have hr : φ.rOut/φ.rIn = 2 := by rw [h]; field_simp [φ.rIn_pos.ne']
  simp only [hr,base,doubleRadiusBump,div_one,mul_one,inv_one,one_smul,sub_zero]

private theorem bump_mass_scale (φ : ContDiffBump (0 : SpaceTime)) (h : φ.rOut = 2*φ.rIn) :
    (∫ x, φ x) = φ.rIn^dimension * mass := by
  simp_rw [bump_raw_scale φ h]
  exact Measure.integral_comp_inv_smul_of_nonneg volume (base : SpaceTime → ℝ) (R := φ.rIn) (hR := φ.rIn_pos.le)

private theorem density_scale (φ : ContDiffBump (0 : SpaceTime)) (h : φ.rOut = 2*φ.rIn) :
    φ.normed volume = fun x => (φ.rIn^dimension * mass)⁻¹ * base (φ.rIn⁻¹ • x) := by
  funext x
  rw [ContDiffBump.normed_def,bump_mass_scale φ h,bump_raw_scale φ h,div_eq_mul_inv,mul_comm]

private theorem derivative_scale (φ : ContDiffBump (0 : SpaceTime)) (h : φ.rOut = 2*φ.rIn) (z d : SpaceTime) :
    fderiv ℝ (φ.normed volume) z d =
      (φ.rIn^dimension * mass)⁻¹ * (φ.rIn⁻¹ * fderiv ℝ (base : SpaceTime → ℝ) (φ.rIn⁻¹ • z) d) := by
  let S := φ.rIn⁻¹ • ContinuousLinearMap.id ℝ SpaceTime
  have hbase : ContDiff ℝ 1 (base : SpaceTime → ℝ) := base.contDiff
  have db := (hbase.differentiable one_ne_zero (S z)).hasFDerivAt
  have H := (db.comp z S.hasFDerivAt).const_smul ((φ.rIn^dimension*mass)⁻¹)
  change HasFDerivAt (fun x => (φ.rIn^dimension*mass)⁻¹ * base (φ.rIn⁻¹ • x)) _ z at H
  rw [density_scale φ h,H.fderiv]
  simp [S,smul_eq_mul]

/-- The same constant works for every scale, point and direction. -/
theorem kernel_derivative_majorant : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (y d : SpaceTime),
    ‖fderiv ℝ (smoothingKernel n) y d‖ * ‖y‖ ≤ C * ‖d‖ * (widerBump n).normed volume y := by
  have hbase : ContDiff ℝ 1 (base : SpaceTime → ℝ) := base.contDiff
  obtain ⟨B,hB⟩ := (base.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hbase.continuous_fderiv one_ne_zero)
  let M := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine ⟨2*(2:ℝ)^dimension*M,by positivity,?_⟩
  intro n y d
  let r := smoothingRadius n / 2
  have hr : 0 < r := half_pos (smoothingRadius_pos n)
  have hr2 : smoothingRadius n = 2*r := by dsimp [r]; ring
  let K := (r^dimension*mass)⁻¹
  have hK : 0 < K := inv_pos.mpr (mul_pos (pow_pos hr _) mass_pos)
  change ‖fderiv ℝ ((smoothingBump n).normed volume) y d‖ * ‖y‖ ≤ _
  by_cases hy : ‖y‖ ≤ smoothingRadius n
  · have hd := derivative_scale (smoothingBump n) hr2 y d
    change fderiv ℝ ((smoothingBump n).normed volume) y d =
      K * (r⁻¹ * fderiv ℝ (base : SpaceTime → ℝ) (r⁻¹ • y) d) at hd
    have hdb := ((fderiv ℝ (base : SpaceTime → ℝ) (r⁻¹ • y)).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left B 1)) (norm_nonneg d))
    have hw : (widerBump n).normed volume y = ((2*r)^dimension * mass)⁻¹ := by
      have hs : y ∈ closedBall (0:SpaceTime) (widerBump n).rIn := by
        change dist y 0 ≤ smoothingRadius n
        rwa [dist_zero_right]
      rw [ContDiffBump.normed_def,(widerBump n).one_of_mem_closedBall hs,
        bump_mass_scale (widerBump n) rfl]
      change 1/(smoothingRadius n^dimension*mass) = _
      rw [hr2,one_div]
    rw [hd,hw,norm_mul,norm_mul,Real.norm_of_nonneg hK.le,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ ≤ (K*(r⁻¹*(M*‖d‖)))*(2*r) := mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdb (inv_nonneg.mpr hr.le)) hK.le)
        (hy.trans_eq hr2) (norm_nonneg _) (by positivity)
      _ = _ := by
        dsimp [K]
        rw [mul_pow]
        field_simp [hr.ne',mass_pos.ne']
  · have hout : y ∉ tsupport ((smoothingBump n).normed volume) := by
      rw [(smoothingBump n).tsupport_normed_eq,mem_closedBall,dist_zero_right]
      exact hy
    rw [fderiv_of_notMem_tsupport ℝ hout]
    simp only [zero_apply,norm_zero,zero_mul]
    exact mul_nonneg (by positivity) ((widerBump n).nonneg_normed y)

end ChaplyginBlowup.Acoustic
