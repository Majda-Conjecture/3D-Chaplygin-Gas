import ChaplyginBlowup.RadialPowerEnvelope
import ChaplyginBlowup.CoupledInverseThreshold
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The two radial increments in the strict-margin proof. The packet
indicator and the mean power tail retain their own exact radial budgets. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_radialIndicator_budget (T R : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let χ := (Iio R).indicator (fun _ : ℝ => (1:ℝ))
    eLpNorm χ 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm χ 4 μ =
      ENNReal.ofReal R+(ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal R)^(1/4:ℝ) := by
  intro μ χ
  have hVol : (μ.restrict (Iio R)) univ = ENNReal.ofReal R := by
    rw [Measure.restrict_apply_univ]
    dsimp only [μ]
    rw [Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,sub_zero]
  have h₁ : eLpNorm χ 1 μ = ENNReal.ofReal R := by
    dsimp only [χ]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iio,eLpNorm_const' _ (by norm_num) (by norm_num),hVol]
    simp only [Real.enorm_of_nonneg zero_le_one,ENNReal.ofReal_one,one_mul,ENNReal.toReal_one,div_one,ENNReal.rpow_one]
  have h₄ : eLpNorm χ 4 μ = (ENNReal.ofReal R)^(1/4:ℝ) := by
    dsimp only [χ]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iio,eLpNorm_const' _ (by norm_num) (by norm_num),hVol]
    simp only [Real.enorm_of_nonneg zero_le_one,ENNReal.ofReal_one,one_mul,ENNReal.toReal_ofNat,one_div]
  rw [h₁,h₄]

theorem preparedPacket_radialIncrement_budget {T a R W A M : ℝ}
    (ha : 1 < a) (hR : 0 < R) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (B : ℝ → ℝ) (hB : Measurable B) (hBM : AntitoneOn B (Ioi 0)) (hB₀ : ∀ r, 0 ≤ B r) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let budget (F : ℝ → ℝ) := eLpNorm F 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm F 4 μ
    let χ := (Iio W).indicator (fun _ : ℝ => (1:ℝ))
    let Δ := A • χ+M • radialPowerEnvelope a R
    let D := B+Δ
    Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ r, 0 ≤ D r) ∧
      budget D ≤ budget B+ENNReal.ofReal A*(ENNReal.ofReal W+
        (ENNReal.ofReal T)^(3/4:ℝ)*(ENNReal.ofReal W)^(1/4:ℝ))+
        ENNReal.ofReal M*(ENNReal.ofReal (R*(1+(a-1)⁻¹))+
          (ENNReal.ofReal T)^(3/4:ℝ)*ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ))) := by
  intro μ budget χ Δ D
  have hχ : Measurable χ := measurable_const.indicator measurableSet_Iio
  have hTail := (radialPowerEnvelope_continuous a R).measurable
  have hI : Antitone χ := by
    intro x y hxy
    by_cases hy : y < W
    · have hx := hxy.trans_lt hy
      have hx' : x ∈ Iio W := hx
      have hy' : y ∈ Iio W := hy
      simp only [χ,indicator_of_mem hx',indicator_of_mem hy',le_rfl]
    · have hy' : y ∉ Iio W := hy
      rw [show χ y = 0 from indicator_of_notMem hy' _]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hχ₀ (r : ℝ) : 0 ≤ χ r := indicator_nonneg (fun _ _ => zero_le_one) _
  have ha₀ := zero_le_one.trans ha.le
  have hPower₀ (r : ℝ) := (radialPowerEnvelope_pos a R r).le
  have hPower := radialPowerEnvelope_antitone ha₀ hR
  have hMeas₁ := hχ.const_smul A
  have hMeas₂ := hTail.const_smul M
  have hΔ : Measurable Δ := hMeas₁.add hMeas₂
  have hAdd {F G : ℝ → ℝ} (hF : Measurable F) (hG : Measurable G) : budget (F+G) ≤ budget F+budget G := by
    have h₁ := eLpNorm_add_le (μ := μ) (p := 1) hF.aestronglyMeasurable hG.aestronglyMeasurable (by norm_num)
    have h₄ := eLpNorm_add_le (μ := μ) (p := 4) hF.aestronglyMeasurable hG.aestronglyMeasurable (by norm_num)
    dsimp only [budget]
    rw [← add_add_add_comm,← mul_add]
    exact add_le_add h₁ (mul_le_mul_right h₄ _)
  refine ⟨hB.add hΔ,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact add_le_add (hBM hx hy hxy) (add_le_add (mul_le_mul_of_nonneg_left (hI hxy) hA)
      (mul_le_mul_of_nonneg_left (hPower hxy) hM))
  · intro r
    exact add_nonneg (hB₀ r) (add_nonneg (mul_nonneg hA (hχ₀ r)) (mul_nonneg hM (hPower₀ r)))
  · have h₁ : eLpNorm (radialPowerEnvelope a R) 1 μ = ENNReal.ofReal (R*(1+(a-1)⁻¹)) := by
      simpa only [μ,ENNReal.toReal_one,mul_one,div_one,Real.rpow_one] using
        eLpNorm_radialPowerEnvelope (p := 1) (a := a) hR (by simp) (by simpa only [ENNReal.toReal_one,mul_one] using ha)
    have h₄ : eLpNorm (radialPowerEnvelope a R) 4 μ = ENNReal.ofReal ((R*(1+(4*a-1)⁻¹))^(1/4:ℝ)) := by
      simpa only [μ,ENNReal.toReal_ofNat,mul_comm a 4] using
        eLpNorm_radialPowerEnvelope (p := 4) (a := a) hR (by norm_num)
          (by simp only [ENNReal.toReal_ofNat]; linarith only [ha])
    have hA' : budget (A • χ) = ENNReal.ofReal A*budget χ := by
      simpa only [Real.enorm_of_nonneg hA] using radial_inverse_budget_smul T A χ
    have hM' : budget (M • radialPowerEnvelope a R) = ENNReal.ofReal M*budget (radialPowerEnvelope a R) := by
      simpa only [Real.enorm_of_nonneg hM] using radial_inverse_budget_smul T M (radialPowerEnvelope a R)
    calc
      _ ≤ budget B+budget Δ := hAdd hB hΔ
      _ ≤ budget B+(budget (A • χ)+budget (M • radialPowerEnvelope a R)) := add_le_add le_rfl (hAdd hMeas₁ hMeas₂)
      _ = _ := by
        rw [hA',hM',show budget χ = _ from preparedPacket_radialIndicator_budget T W]
        dsimp only [budget]
        rw [h₁,h₄,← add_assoc]

end ChaplyginBlowup.Acoustic
