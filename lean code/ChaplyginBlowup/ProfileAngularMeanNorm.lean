import ChaplyginBlowup.ProfileAngularPrimitive
import ChaplyginBlowup.SpaceTimeApproximation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Averaging one angular period is contractive for the spatial essential
supremum and the normalized product L² energy used by the mean source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_averageOf_le_of_interval_bound {P B : ℝ} (hP : 0 < P) (u : ℝ → E)
    (h : ∀ θ ∈ Icc 0 P, ‖u θ‖ ≤ B) : ‖averageOf P u‖ ≤ B := by
  have hInt : ‖∫ θ in 0..P, u θ‖ ≤ B*P := by
    simpa only [sub_zero,abs_of_pos hP] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := P) (f := u) (C := B) (fun θ hθ => h θ
        (Ioc_subset_Icc_self (by simpa only [uIoc_of_le hP.le] using hθ)))
  unfold averageOf
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hP)]
  refine (mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hP.le)).trans_eq ?_
  calc
    _ = (P⁻¹*P)*B := by ring
    _ = B := by rw [inv_mul_cancel₀ hP.ne',one_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
theorem memLp_and_lpNorm_averageOf_two_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {P : ℝ} (hP : 0 < P) (F : X × ℝ → E) :
    let ν : Measure ℝ := (ENNReal.ofReal P)⁻¹ • volume.restrict (Ioc 0 P)
    let U (x : X) := averageOf P (fun θ => F (x,θ))
    MemLp F 2 (μ.prod ν) → MemLp U 2 μ ∧ lpNorm U 2 μ ≤ lpNorm F 2 (μ.prod ν) := by
  intro ν U hF
  let : IsProbabilityMeasure ν := by
    constructor
    change (ENNReal.ofReal P)⁻¹ * (volume.restrict (Ioc 0 P)) univ = 1
    rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hP) ENNReal.ofReal_ne_top
  have he (x : X) : U x = ∫ θ, F (x,θ) ∂ν := by
    change P⁻¹ • (∫ θ in 0..P, F (x,θ)) = _
    rw [intervalIntegral.integral_of_le hP.le,show ν = (ENNReal.ofReal P)⁻¹ • volume.restrict (Ioc 0 P) by rfl,
      integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hP.le]
  have hEq : U = fun x => ∫ θ, F (x,θ) ∂ν := funext he
  have hm := hF.aestronglyMeasurable
  have hMeas : AEStronglyMeasurable U μ := by
    rw [hEq]
    exact hm.integral_prod_right'
  have hL2 : eLpNorm U 2 μ ≤ eLpNorm F 2 (μ.prod ν) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
    simp only [ENNReal.rpow_two]
    rw [hEq]
    refine (Acoustic.average_l2_sq_le F hm).trans_eq ?_
    simp_rw [Dyadic.l2_square_integral]
    exact (lintegral_prod_symm (fun z => ‖F z‖ₑ^2) (hm.enorm.pow_const (2:ℕ))).symm
  exact ⟨⟨hMeas,hL2.trans_lt hF.eLpNorm_lt_top⟩,by
    rw [← toReal_eLpNorm hMeas,← toReal_eLpNorm hm]
    exact ENNReal.toReal_mono hF.eLpNorm_ne_top hL2⟩

end ChaplyginBlowup.Angle
