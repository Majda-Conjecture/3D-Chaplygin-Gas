import ChaplyginBlowup.PacketCurvatureBound
import ChaplyginBlowup.OuterUniformTailBudget

/-! The two ray windows in OpenAI Euler §4.3–4.6 provide different
estimates for the Chaplygin enthalpy Hessian: the sign after activation,
and the small amplitude before activation. The resulting upper bounds
sum over layers with the fixed Mach scaling. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open EulerPacketNormalizedPrimary

theorem leadingPacket_hessian_upper_of_ray_windows {m u : Space} (hm : m ≠ 0)
    (M : Space →L[ℝ] Space) {μ α χ ν A B F a d s : ℝ}
    (hα : 0 ≤ α) (hχ : χ ∈ Icc 0 1) (hν : 0 < ν) (hA : 0 ≤ A)
    (hM : ‖M‖ ≤ B) (hF : 0 ≤ F) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hWindow : (0 ≤ ⟪m,M u⟫ ∧ -s ≤ F ∧ α*‖m‖*‖u‖ ≤ ν*A*a) ∨
      (|s| ≤ F/ν ∧ α*‖m‖*‖u‖ ≤ ν*A*d))
    (x : Space) :
    ⟪leadingPacketEnthalpyHessian m (μ^2*α*χ) (⟪m,M u⟫*s) x,x⟫ ≤
      (2*μ^2*A*B*F*(ν*a+d))*‖x‖^2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hM
  have hAttr : |α*χ*⟪m,M u⟫| ≤ B*(α*‖m‖*‖u‖) := by
    have hBound : |⟪m,M u⟫| ≤ ‖m‖*(B*‖u‖) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        (M.le_of_opNorm_le hM u) (norm_nonneg _))
    rw [abs_mul,abs_of_nonneg (mul_nonneg hα hχ.1)]
    calc
      _ ≤ α*|⟪m,M u⟫| :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα hχ.2) (abs_nonneg _)
      _ ≤ α*(‖m‖*(B*‖u‖)) := mul_le_mul_of_nonneg_left hBound hα
      _ = _ := by ring
  have hCoef : -(α*χ*⟪m,M u⟫*s) ≤ A*B*F*(ν*a+d) := by
    rcases hWindow with ⟨hSign,hSlope,hAmp⟩ | ⟨hSlope,hAmp⟩
    · have hAttr₀ : 0 ≤ α*χ*⟪m,M u⟫ := mul_nonneg (mul_nonneg hα hχ.1) hSign
      have hTime : α*χ*⟪m,M u⟫ ≤ B*(ν*A*a) :=
        (le_abs_self _).trans (hAttr.trans (mul_le_mul_of_nonneg_left hAmp hB))
      calc
        _ = α*χ*⟪m,M u⟫*(-s) := by ring
        _ ≤ α*χ*⟪m,M u⟫*F := mul_le_mul_of_nonneg_left hSlope hAttr₀
        _ ≤ B*(ν*A*a)*F := mul_le_mul_of_nonneg_right hTime hF
        _ = A*B*F*(ν*a) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd) (by positivity)
    · calc
        _ ≤ |α*χ*⟪m,M u⟫*s| := neg_le_abs _
        _ = |α*χ*⟪m,M u⟫| * |s| := abs_mul _ _
        _ ≤ (B*(ν*A*d))*(F/ν) := mul_le_mul
          (hAttr.trans (mul_le_mul_of_nonneg_left hAmp hB)) hSlope (abs_nonneg _) (by positivity)
        _ = A*B*F*d := by field_simp [hν.ne'] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hν.le ha)) (by positivity)
  have hMul : -2*(μ^2*α*χ)*(⟪m,M u⟫*s) ≤ 2*μ^2*A*B*F*(ν*a+d) := by
    calc
      _ = (2*μ^2)*(-(α*χ*⟪m,M u⟫*s)) := by ring
      _ ≤ (2*μ^2)*(A*B*F*(ν*a+d)) := mul_le_mul_of_nonneg_left hCoef (by positivity)
      _ = _ := by ring
  have hInner : |⟪unit m,x⟫| ≤ ‖x‖ := by
    simpa only [unit_norm hm,one_mul] using abs_real_inner_le_norm (unit m) x
  have hSquare : ⟪unit m,x⟫^2 ≤ ‖x‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hInner 2
  simp only [leadingPacketEnthalpyHessian,smul_apply,rankOne_apply,real_inner_smul_left,← pow_two]
  exact (mul_le_mul_of_nonneg_right hMul (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hSquare (by positivity))

theorem outer_hessian_upper_of_summable_increments {ι : Type*}
    (H : ℕ → ι → Space →L[ℝ] Space) (U : ℕ → Set ι) (hU : Antitone U)
    {K : ℝ} (e : ℕ → ℝ) (he₀ : ∀ n, 0 ≤ e n) (he : Summable e)
    (hInit : ∀ z ∈ U 0, ∀ x, ⟪H 0 z x,x⟫ ≤ K*‖x‖^2)
    (hStep : ∀ n z, z ∈ U (n+1) → ∀ x,
      ⟪(H (n+1) z-H n z) x,x⟫ ≤ e n*‖x‖^2) :
    ∀ n z, z ∈ U n → ∀ x, ⟪H n z x,x⟫ ≤ (K+∑' j,e j)*‖x‖^2 := by
  have hPartial (n : ℕ) : ∀ z ∈ U n, ∀ x,
      ⟪H n z x,x⟫ ≤ (K+∑ j ∈ Finset.range n,e j)*‖x‖^2 := by
    induction n with
    | zero => simpa only [Finset.range_zero,Finset.sum_empty,add_zero] using hInit
    | succ n ih =>
      intro z hz x
      have ha := ih z (hU (Nat.le_succ n) hz) x
      have hb := hStep n z hz x
      simp only [sub_apply,inner_sub_left] at hb
      rw [Finset.sum_range_succ]
      linarith only [ha,hb]
  intro n z hz x
  exact (hPartial n z hz x).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (he.sum_le_tsum (Finset.range n) (fun j _ => he₀ j)) K) (sq_nonneg _))

theorem eventually_outer_hessian_mach_budget {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ) {D : ℝ}
    (hD : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop,
      let μ := x^(-D)
      let e (n : ℕ) := Real.exp (-b*outerFastScale (x^(1/4:ℝ)) n)
      Summable e ∧ (1+μ⁻¹^2)*(∑' n,e n) < δ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_outer_exponential_tail_polynomial_budget (by norm_num : (0:ℝ) < 1/4)
      hb (half_pos hδ) (2*D)] with x hx h
  intro μ e
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hPower : μ⁻¹^2 = x^(2*D) := by
    change (x^(-D))⁻¹^2 = x^(2*D)
    rw [Real.rpow_neg hx₀,inv_inv,← Real.rpow_natCast _ 2,← Real.rpow_mul hx₀]
    norm_num <;> ring
  have hOne : 1 ≤ x^(2*D) := Real.one_le_rpow hx (by positivity)
  have hN : 0 ≤ ∑' n,e n := tsum_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨h.1,?_⟩
  calc
    _ ≤ (2*x^(2*D))*(∑' n,e n) := mul_le_mul_of_nonneg_right (by rw [hPower]; linarith) hN
    _ = 2*(x^(2*D)*(∑' n,e n)) := by ring
    _ < δ := by linarith only [h.2]

end ChaplyginBlowup.Acoustic
