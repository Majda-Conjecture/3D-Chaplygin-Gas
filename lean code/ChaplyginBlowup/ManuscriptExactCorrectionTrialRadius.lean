import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The retained-order loss and the trial radius can both be paid before
choosing the finite cutoff, so the exact correction is in the same trial. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem manuscriptExactCorrection_rate_le_trialRadius {Cq γ G freq : ℝ}
    (hG : 0 ≤ G) (hγ : 0 ≤ γ) (N : ℕ) (hN : (Cq+γ)*G ≤ (N:ℝ)*Real.log freq) :
    Cq*G ≤ (N:ℝ)*Real.log freq ∧
    Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ Real.exp (-γ*G) := by
  have hone := mul_nonneg hγ hG
  rw [add_mul] at hN
  exact ⟨by linarith only [hone,hN],Real.exp_le_exp.mpr (by linarith only [hN])⟩

end ChaplyginBlowup.Acoustic
