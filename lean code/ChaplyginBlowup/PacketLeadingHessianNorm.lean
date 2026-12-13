import ChaplyginBlowup.PacketCurvatureBound

/-! Absolute bound for the normalized rank-one leading Hessian. The unit
covector contributes norm one, so there is no extra power of its norm. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open EulerPacketNormalizedPrimary

theorem leadingPacketEnthalpyHessian_norm_le
    (m a : Space) (J : Space →L[ℝ] Space) (slope : ℝ) :
    ‖leadingPacketEnthalpyHessian m 1 (⟪m,J a⟫_ℝ*slope)‖ ≤
      2*‖J‖*(|slope| * ‖a‖*‖m‖) := by
  have hM : ‖unit m‖ ≤ 1 := by
    by_cases h : m = 0
    · simp [h,unit]
    · exact (unit_norm h).le
  have hR : ‖rankOne ℝ (unit m) (unit m)‖ ≤ 1 := by
    rw [norm_rankOne]
    exact (mul_le_mul hM hM (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hI : |⟪m,J a⟫_ℝ| ≤ ‖m‖*(‖J‖*‖a‖) := (abs_real_inner_le_norm m (J a)).trans
    (mul_le_mul_of_nonneg_left (J.le_opNorm a) (norm_nonneg _))
  have h : ‖-2*1*(⟪m,J a⟫_ℝ*slope)‖ = 2*(|⟪m,J a⟫_ℝ| * |slope|) := by
    simp [Real.norm_eq_abs,abs_mul]
  rw [leadingPacketEnthalpyHessian,norm_smul,h]
  calc
    _ ≤ (2*(|⟪m,J a⟫_ℝ| * |slope|))*1 := mul_le_mul_of_nonneg_left hR (by positivity)
    _ ≤ 2*(‖m‖*(‖J‖*‖a‖)*|slope|) :=
      (mul_one _).le.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hI (abs_nonneg _)) zero_le_two)
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
