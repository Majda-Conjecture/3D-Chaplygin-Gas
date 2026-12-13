import ChaplyginBlowup.EnvelopeMultipliers
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! The three sizes required for the coupled energy inverse come from the
same L¹ and L⁴ envelope, with the time powers in the manuscript. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Dyadic

private theorem holderThreeSix : ENNReal.HolderTriple 3 6 2 := ⟨by
  have h₃ : (3:ℝ≥0) ≠ 0 := by norm_num
  have h₆ : (6:ℝ≥0) ≠ 0 := by norm_num
  have h₂ : (2:ℝ≥0) ≠ 0 := by norm_num
  have h : (3:ℝ≥0)⁻¹+6⁻¹=2⁻¹ := by
    apply NNReal.eq
    push_cast <;> norm_num
  simpa only [ENNReal.coe_add,ENNReal.coe_inv h₃,ENNReal.coe_inv h₆,ENNReal.coe_inv h₂,
    ENNReal.coe_ofNat] using congrArg (fun x : ℝ≥0 => (x:ℝ≥0∞)) h⟩

private theorem envelope_l2_interpolation {μ : Measure ℝ} {B : ℝ → ℝ}
    (hB : AEStronglyMeasurable B μ) :
    eLpNorm B 2 μ ≤ (eLpNorm B 1 μ)^(1/3:ℝ)*(eLpNorm B 4 μ)^(2/3:ℝ) := by
  let f (r : ℝ) := ‖B r‖^(1/3:ℝ)
  let g (r : ℝ) := ‖B r‖^(2/3:ℝ)
  have hf : AEStronglyMeasurable f μ :=
    (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hB.norm
  have hg : AEStronglyMeasurable g μ :=
    (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hB.norm
  let _ : ENNReal.HolderTriple 3 6 2 := holderThreeSix
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 3) (q := 6) (r := 2)
    hf hg (· * ·) 1 (Eventually.of_forall fun _ => by rw [norm_mul,NNReal.coe_one,one_mul])
  have hNorm : eLpNorm (fun r => f r*g r) 2 μ = eLpNorm B 2 μ := by
    apply eLpNorm_congr_enorm_ae
    filter_upwards with r
    change ‖‖B r‖^(1/3:ℝ)*‖B r‖^(2/3:ℝ)‖ₑ = ‖B r‖ₑ
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num),
      show (1:ℝ)/3+2/3 = 1 from by norm_num,Real.rpow_one]
    simp
  have h₁ : (3:ℝ≥0∞)*ENNReal.ofReal (1/3) = 1 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h₂ : (6:ℝ≥0∞)*ENNReal.ofReal (2/3) = 4 := by
    rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hNorm,show eLpNorm f 3 μ = (eLpNorm B 1 μ)^(1/3:ℝ) by
    dsimp only [f]
    rw [eLpNorm_norm_rpow _ (by norm_num),h₁],
    show eLpNorm g 6 μ = (eLpNorm B 4 μ)^(2/3:ℝ) by
      dsimp only [g]
      rw [eLpNorm_norm_rpow _ (by norm_num),h₂]] at h
  simpa only [ENNReal.coe_one,one_mul] using h

theorem radial_coupling_budget {T : ℝ} {B : ℝ → ℝ}
    (hB : AEStronglyMeasurable B (volume.restrict (Set.Ioi 0))) :
    let μ := volume.restrict (Set.Ioi (0:ℝ))
    let a := ENNReal.ofReal T
    let n := eLpNorm B 1 μ+a^(3/4:ℝ)*eLpNorm B 4 μ
    eLpNorm B 1 μ ≤ n ∧
    a^(1/2:ℝ)*eLpNorm B 2 μ ≤ n ∧
    a^(3/2:ℝ)*eLpNorm (fun r => B r^2) 2 μ ≤ n^2 := by
  intro μ a n
  let f := eLpNorm B 1 μ
  let g := a^(3/4:ℝ)*eLpNorm B 4 μ
  have hf : f ≤ n := le_self_add
  have hg : g ≤ n := le_add_self
  refine ⟨hf,?_,?_⟩
  · have ht : a^(1/2:ℝ) = (a^(3/4:ℝ))^(2/3:ℝ) := by
      rw [← ENNReal.rpow_mul]
      norm_num
    calc
      _ ≤ a^(1/2:ℝ)*(f^(1/3:ℝ)*(eLpNorm B 4 μ)^(2/3:ℝ)) :=
        mul_le_mul_right (envelope_l2_interpolation hB) _
      _ = f^(1/3:ℝ)*g^(2/3:ℝ) := by
        dsimp only [g]
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ht]
        ac_rfl
      _ ≤ n^(1/3:ℝ)*n^(2/3:ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hf (by norm_num)) (ENNReal.rpow_le_rpow hg (by norm_num))
      _ = n := by
        rw [← ENNReal.rpow_add_of_nonneg (1/3) (2/3) (by norm_num) (by norm_num)]
        norm_num
  · have h : eLpNorm (fun r => B r^2) 2 μ = (eLpNorm B 4 μ)^2 := by
      have he := eLpNorm_norm_rpow (p := 2) (μ := μ) B (q := 2) (by norm_num)
      norm_num [Real.rpow_natCast,ENNReal.rpow_natCast,Real.norm_eq_abs,sq_abs] at he
      exact he
    have ht : a^(3/2:ℝ) = (a^(3/4:ℝ))^2 := by
      rw [← ENNReal.rpow_mul_natCast]
      norm_num
    rw [h,ht,← mul_pow]
    exact pow_le_pow_left' hg 2

end ChaplyginBlowup.Dyadic
