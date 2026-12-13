import ChaplyginBlowup.ExactClosedParentRadialFeedback

/-! Fix a positive allowance for the same exact parent's radial feedback
before choosing a retained order or visiting a layer. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic
open Helmholtz

/-- The radial size of the same parent can be paid by both the mean inverse
and the exact correction using only their fixed positive allowances. -/
theorem preparedPacket_commonParentRadialBudget {d D ν εmean εsolver Qmax : ℝ}
    (hd : 0 < d) (hMean : 0 < εmean) (hSolver : 0 < εsolver) (hQ : 0 < Qmax) :
    let Qrad := max 2 (3*D+ν*D)
    let ε := min εsolver (Qmax^(3/4:ℝ))
    let δ₀ := min (annularDensityThreshold*d/4) (min εmean (ε/2)/Qrad)
    0 < ε ∧ ε ≤ εsolver ∧ ε^(4/3:ℝ) ≤ Qmax ∧ 0 < δ₀ ∧
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ →
        δ ≤ annularDensityThreshold*d/4 ∧ Qrad*δ ≤ εmean ∧
        (Qrad*δ)^(4/3:ℝ) ≤ Qmax ∧ Qrad*δ ≤ ε/2 := by
  intro Qrad ε δ₀
  have hQrad : 0 < Qrad := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  have hε : 0 < ε := lt_min hSolver (Real.rpow_pos_of_pos hQ _)
  have hRound : (Qmax^(3/4:ℝ))^(4/3:ℝ) = Qmax := by
    rw [← Real.rpow_mul hQ.le,show (3/4:ℝ)*(4/3) = 1 by norm_num,Real.rpow_one]
  have hεQ : ε^(4/3:ℝ) ≤ Qmax :=
    (Real.rpow_le_rpow hε.le (min_le_right _ _) (by norm_num)).trans_eq hRound
  have hδ₀ : 0 < δ₀ :=
    lt_min (div_pos (mul_pos annularDensityThreshold_pos hd) (by norm_num))
      (div_pos (lt_min hMean (half_pos hε)) hQrad)
  refine ⟨hε,min_le_left _ _,hεQ,hδ₀,?_⟩
  intro δ hδ hδcap
  have hPay : Qrad*δ ≤ min εmean (ε/2) := by
    rw [mul_comm]
    exact (le_div_iff₀ hQrad).mp (hδcap.trans (min_le_right _ _))
  have hHalf := hPay.trans (min_le_right _ _)
  have hPower := Real.rpow_le_rpow (mul_nonneg hQrad.le hδ)
    (hHalf.trans (half_le_self hε.le)) (by norm_num : (0:ℝ) ≤ 4/3)
  exact ⟨hδcap.trans (min_le_left _ _),hPay.trans (min_le_left _ _),hPower.trans hεQ,hHalf⟩

end ChaplyginBlowup.Acoustic
