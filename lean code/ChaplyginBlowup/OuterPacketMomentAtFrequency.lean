import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two radial moments of one outer increment at the frequency
prescribed in Section 6.5. The support term retains the sharp fast shear. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8500000 in
theorem outerPacketMoment_at_quarter_frequency
    {z μ C R₀ Rmean Rcorr p : ℝ} (hz : 1 ≤ z)
    (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hC : 0 ≤ C)
    (hp : (1:ℝ)/4 ≤ p) (hp₁ : p ≤ 1)
    (hR₀ : 0 ≤ R₀) (hRmean : 0 ≤ Rmean) (hRcorr : 0 ≤ Rcorr) :
    let f := z^(3/2:ℝ)
    let freq := Real.exp f
    let Y := Real.exp (f/4)
    let A := Real.exp z
    R₀ ≤ Real.exp (-7*z) → Rmean ≤ Y → Rcorr ≤ Y →
    (C*μ*A+Y/freq)*R₀^p+(Y/freq^2)*Rmean^p+(Y/freq^2)*Rcorr^p ≤
      (C+3)*Real.exp (-(1/2:ℝ)*z) := by
  intro f freq Y A hSize hMean hCorr
  have hz₀ := zero_le_one.trans hz
  have hp₀ : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 1/4).trans hp
  have hf : z ≤ f := calc
    z = z^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_exp (div_nonneg (hz₀.trans hf) (by norm_num))
  have hR₁ : R₀ ≤ 1 := hSize.trans (Real.exp_le_one_iff.mpr (by linarith only [hz₀]))
  let M := Real.exp (-(1/2:ℝ)*z)
  have main : A*R₀^p ≤ M := calc
    _ ≤ A*(Real.exp (-7*z))^p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀ hSize hp₀) (Real.exp_nonneg _)
    _ = Real.exp (z+(-7*z)*p) := by dsimp only [A]; rw [Real.exp_add,Real.exp_mul (-7*z) p]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hp hz₀
      linarith only [h,hz₀]
  have leading : (C*μ*A)*R₀^p ≤ C*M := calc
    _ = (C*μ)*(A*R₀^p) := by ring
    _ ≤ (C*μ)*M := mul_le_mul_of_nonneg_left main (mul_nonneg hC hμ)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hμ₁) (Real.exp_nonneg _)
  have hRestInside : (Y/freq)*R₀^p ≤ M := calc
    _ ≤ Y/freq := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hR₀ hR₁ hp₀)
    _ = Real.exp (-(3/4:ℝ)*f) := by
      dsimp only [Y,freq]
      rw [← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hf,hz₀])
  have hTail {R : ℝ} (hR : 0 ≤ R) (h : R ≤ Y) : (Y/freq^2)*R^p ≤ M := by
    have cap : R^p ≤ Y :=
      (Real.rpow_le_rpow hR h hp₀).trans
        ((Real.rpow_le_rpow_of_exponent_le hY hp₁).trans_eq (Real.rpow_one _))
    calc
      _ ≤ (Y/freq^2)*Y := mul_le_mul_of_nonneg_left cap (by positivity)
      _ = Real.exp (-(3/2:ℝ)*f) := by
        dsimp only [Y,freq]
        rw [show (Real.exp f)^2 = Real.exp (2*f) by simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul f 2).symm,
          ← Real.exp_sub,← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hf,hz₀])
  rw [add_mul]
  have h := add_le_add (add_le_add (add_le_add leading hRestInside) (hTail hRmean hMean)) (hTail hRcorr hCorr)
  exact h.trans_eq (by dsimp only [M]; ring)

end ChaplyginBlowup.Acoustic
