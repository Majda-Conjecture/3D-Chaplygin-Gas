import ChaplyginBlowup.OuterScaleWidths
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The history estimates in the fixed Mach number iteration, with the
same frequency and exponents as the physical packet update. -/

noncomputable section

open Filter

namespace ChaplyginBlowup.Acoustic

/-- For large layer scales, the finite-order coefficient and width losses
fit in a quarter frequency power, and the leading packet is small on the
entire earlier time interval. -/
theorem eventually_outerHistory_exponents {d : ℝ} (hd : 0 < d) (K : ℝ) :
    ∀ᶠ y : ℝ in atTop,
      K*y^(5/8:ℝ) ≤ y^(3/4:ℝ)/4 ∧
      -d*y+K*y^(7/8:ℝ) ≤ -2*y^(3/4:ℝ) ∧ 16 ≤ Real.exp (y^(3/4:ℝ)) := by
  have h₁ := tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8))
    (max (4*K) (2*K/d))
  have h₂ := tendsto_atTop.1 (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)) (4/d)
  have h₃ := tendsto_atTop.1
    (Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/4))) 16
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁,h₂,h₃] with y hy hy₁ hy₂ hy₃
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  have hr₁ : y^(5/8:ℝ)*y^(1/8:ℝ) = y^(3/4:ℝ) := by
    rw [← Real.rpow_add hy₀]
    norm_num
  have hr₂ : y^(7/8:ℝ)*y^(1/8:ℝ) = y := by
    rw [← Real.rpow_add hy₀]
    norm_num
  have hr₃ : y^(3/4:ℝ)*y^(1/4:ℝ) = y := by
    rw [← Real.rpow_add hy₀]
    norm_num
  have hLoss := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hy₁)
    (Real.rpow_nonneg hy₀.le (5/8:ℝ))
  rw [hr₁] at hLoss
  have hLeading : 2*K ≤ d*y^(1/8:ℝ) :=
    ((div_le_iff₀ hd).mp ((le_max_right _ _).trans hy₁)).trans_eq (mul_comm _ _)
  have hLeading' := mul_le_mul_of_nonneg_left hLeading (Real.rpow_nonneg hy₀.le (7/8:ℝ))
  rw [show y^(7/8:ℝ)*(d*y^(1/8:ℝ)) = d*(y^(7/8:ℝ)*y^(1/8:ℝ)) by ring,hr₂] at hLeading'
  have hFrequency : 4 ≤ d*y^(1/4:ℝ) :=
    ((div_le_iff₀ hd).mp hy₂).trans_eq (mul_comm _ _)
  have hFrequency' := mul_le_mul_of_nonneg_left hFrequency (Real.rpow_nonneg hy₀.le (3/4:ℝ))
  rw [show y^(3/4:ℝ)*(d*y^(1/4:ℝ)) = d*(y^(3/4:ℝ)*y^(1/4:ℝ)) by ring,hr₃] at hFrequency'
  exact ⟨by linarith only [hLoss],by linarith only [hLeading',hFrequency'],hy₃⟩

/-- The leading oscillation, mean profile, and Newton error have joint
cost at most the reciprocal frequency on the earlier time interval. -/
theorem outerHistory_error_le {freq A B C : ℝ} (hFreq : 16 ≤ freq)
    (hA : A ≤ freq^(-2:ℝ)) (hB : B ≤ freq^(-7/4:ℝ)) (hC : C ≤ freq^(-3:ℝ)) :
    A+B+C ≤ freq⁻¹ := by
  have h1 : 1 ≤ freq := (by norm_num : (1:ℝ) ≤ 16).trans hFreq
  have hFreqPos : 0 < freq := zero_lt_one.trans_le h1
  have hQuarter : freq^(-(1/2):ℝ) ≤ 1/4 := calc
    _ ≤ (16:ℝ)^(-(1/2):ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hFreq (by norm_num)
    _ = _ := by
      have hSqrt : Real.sqrt (16:ℝ) = 4 := by
        rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
      rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,hSqrt]
      norm_num
  have hBound (r : ℝ) (hr : r ≤ -3/2) : freq^r ≤ (1/4)*freq⁻¹ := calc
    _ ≤ freq^(-3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hr
    _ = freq^(-(1/2):ℝ)*freq⁻¹ := by
      rw [show (-3/2:ℝ) = -(1/2)+(-1) by norm_num,Real.rpow_add hFreqPos,Real.rpow_neg_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hQuarter (inv_nonneg.mpr hFreqPos.le)
  have hA' := hA.trans (hBound (-2) (by norm_num))
  have hB' := hB.trans (hBound (-7/4) (by norm_num))
  have hC' := hC.trans (hBound (-3) (by norm_num))
  linarith only [hA',hB',hC',inv_nonneg.mpr hFreqPos.le]

/-- Apply the two logarithmic estimates to the actual sum of the three
errors. The Newton loss is bounded by the finite-order coefficient loss
once the localization width is at most one. -/
theorem outerHistory_error_le_of_log_bounds {freq leading loss newton gap : ℝ} (hFreq : 16 ≤ freq)
    (hLeading : 0 < leading) (hLoss : 0 < loss) (hNewton : newton ≤ loss) (hGap : 4 ≤ gap)
    (hLeadingLog : Real.log leading ≤ -2*Real.log freq)
    (hLossLog : Real.log loss ≤ (1/4)*Real.log freq) :
    leading+loss*freq^(-2:ℝ)+newton*freq^(-gap) ≤ freq⁻¹ := by
  have h1 : 1 ≤ freq := (by norm_num : (1:ℝ) ≤ 16).trans hFreq
  have hFreqPos : 0 < freq := zero_lt_one.trans_le h1
  have hLogToPower {x : ℝ} (hx : 0 < x) {r : ℝ}
      (h : Real.log x ≤ r*Real.log freq) : x ≤ freq^r := by
    rw [Real.rpow_def_of_pos hFreqPos,mul_comm,← Real.exp_log hx]
    exact Real.exp_le_exp.mpr h
  apply outerHistory_error_le hFreq (hLogToPower hLeading hLeadingLog)
  · calc
      _ ≤ freq^(1/4:ℝ)*freq^(-2:ℝ) :=
        mul_le_mul_of_nonneg_right (hLogToPower hLoss hLossLog) (Real.rpow_nonneg hFreqPos.le _)
      _ = freq^(-7/4:ℝ) := by rw [← Real.rpow_add hFreqPos] <;> norm_num
  · calc
      _ ≤ freq^(1:ℝ) * freq^(-gap) := mul_le_mul_of_nonneg_right
        (hNewton.trans ((hLogToPower hLoss hLossLog).trans
          (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1/4:ℝ) ≤ 1))))
        (Real.rpow_nonneg hFreqPos.le _)
      _ = freq^((1:ℝ)-gap) := by rw [sub_eq_add_neg,Real.rpow_add hFreqPos]
      _ ≤ freq^(-3:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith only [hGap])

/-- The three finite-stage errors in the history estimate, with the
same localization width and coefficient bound as the packet profile. -/
theorem outerHistory_packet_error_le {freq width amplitude coefficient gap : ℝ}
    (hFreq : 16 ≤ freq) (hWidth : width ∈ Set.Ioc (0:ℝ) 1)
    (hAmplitude : 0 < amplitude) (hCoeff : 0 < coefficient) (hGap : 4 ≤ gap) (m : ℕ)
    (hLeading : Real.log (coefficient*amplitude*freq^m*width^(-(m:ℝ))) ≤ -2*Real.log freq)
    (hLoss : Real.log (coefficient*width^(-(m:ℝ))) ≤ (1/4)*Real.log freq) :
    coefficient*(amplitude*freq^m*width^(-(m:ℝ))+
      freq^(-2:ℝ)*width^(-(m:ℝ))+freq^(-gap)) ≤ freq⁻¹ := by
  have hFreqPos : 0 < freq := (by norm_num : (0:ℝ) < 16).trans_le hFreq
  have hWidthPow : 1 ≤ width^(-(m:ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hWidth.1 hWidth.2 (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hPos := Real.rpow_pos_of_pos hWidth.1 (-(m:ℝ))
  have h := outerHistory_error_le_of_log_bounds hFreq
    (mul_pos (mul_pos (mul_pos hCoeff hAmplitude) (pow_pos hFreqPos m)) hPos)
    (mul_pos hCoeff hPos) (le_mul_of_one_le_right hCoeff.le hWidthPow) hGap hLeading hLoss
  calc
    _ = coefficient*amplitude*freq^m*width^(-(m:ℝ))+
        coefficient*width^(-(m:ℝ))*freq^(-2:ℝ)+coefficient*freq^(-gap) := by ring
    _ ≤ _ := h

end ChaplyginBlowup.Acoustic
