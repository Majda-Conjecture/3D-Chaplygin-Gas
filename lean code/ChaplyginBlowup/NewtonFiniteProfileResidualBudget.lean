import ChaplyginBlowup.NewtonCarlemanControl

/-! The manuscript's common profile bound gives exactly the exponential
initial residual used by the scheduled iteration, with K = N log λ. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

theorem initialGaugeBounds_of_finiteProfile {freq B G : ℝ} (hf : 0 < freq) (N : ℕ)
    (base residual : ℝ≥0∞)
    (h : base+ENNReal.ofReal (freq^N)*residual ≤ ENNReal.ofReal (Real.exp (B*G))) :
    base ≤ ENNReal.ofReal (Real.exp (B*G)) ∧
      residual ≤ ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+B*G)) := by
  have hm : ENNReal.ofReal (freq^N)*residual ≤ ENNReal.ofReal (Real.exp (B*G)) :=
    (le_add_of_nonneg_left bot_le).trans h
  have hK : 0 < freq^N := pow_pos hf _
  have he : Real.exp (-((N:ℝ)*Real.log freq)+B*G)*freq^N = Real.exp (B*G) := by
    rw [← Real.exp_log hf,← Real.exp_nat_mul,← Real.exp_add,Real.log_exp]
    congr 1
    ring
  refine ⟨(le_add_of_nonneg_right bot_le).trans h,?_⟩
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_ne_zero_iff.mpr hK) ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),he]
  exact (mul_comm _ _).trans_le hm

end ChaplyginBlowup.Newton
