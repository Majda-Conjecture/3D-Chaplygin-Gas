import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Time evolution multiplies by the full matrices. Their order zero
uses the actual flow bound, and positive derivatives remove the identity. -/

noncomputable section

open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem closedFlow_fullJacobian_orderEnvelope
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) {Y : Space → Space}
    (h : ∀ (m : ℕ), 0 < m → ∀ x,
      ‖iteratedFDeriv ℝ m Y x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) :
    ∀ (m : ℕ) x, ‖iteratedFDeriv ℝ m (fderiv ℝ Y) x‖ ≤ Real.exp ((2:ℝ)^16*C*G*((m:ℝ)+1)^16) := by
  intro m x
  rw [norm_iteratedFDeriv_fderiv]
  refine (h (m+1) (Nat.succ_pos m) x).trans (Real.exp_le_exp.mpr ?_)
  have hOrder : ((m+1:ℕ):ℝ)+1 ≤ 2*((m:ℝ)+1) := by
    rw [Nat.cast_add,Nat.cast_one,two_mul]
    have hm : (1:ℝ) ≤ (m:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m)
    exact add_le_add le_rfl hm
  have hPow := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg (α := ℝ) (m+1)) zero_le_one) hOrder 16
  rw [mul_pow] at hPow
  exact (mul_le_mul_of_nonneg_left hPow (mul_nonneg hC (zero_le_one.trans hG))).trans_eq (by ac_rfl)

theorem closedFlow_unshiftedMatrix_orderEnvelope
    {C G : ℝ} {F : Space → Space →L[ℝ] Space}
    (hF : ContDiff ℝ ∞ F) (hLow : ∀ x, ‖F x‖ ≤ Real.exp (C*G))
    (hJet : ∀ (m : ℕ) x, ‖iteratedFDeriv ℝ m (fun y => F y-1) x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) :
    ∀ (m : ℕ) x, ‖iteratedFDeriv ℝ m F x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16) := by
  intro m x
  cases m with
  | zero => simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,zero_add,one_pow,mul_one] using hLow x
  | succ m =>
    have hn := ENat.natCast_le_of_coe_top_le_withTop le_rfl (m+1)
    have hSub : iteratedFDeriv ℝ (m+1) (fun y => F y-1) x = iteratedFDeriv ℝ (m+1) F x := by
      change iteratedFDeriv ℝ (m+1) (F-(fun _ => 1)) x = _
      rw [iteratedFDeriv_sub_apply (hF.of_le hn).contDiffAt contDiffAt_const,iteratedFDeriv_succ_const]
      simp only [Pi.zero_apply,sub_zero]
    rw [← hSub]
    exact hJet (m+1) x

end ChaplyginBlowup.Acoustic
