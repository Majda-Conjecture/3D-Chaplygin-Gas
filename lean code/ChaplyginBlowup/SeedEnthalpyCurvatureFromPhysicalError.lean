import ChaplyginBlowup.SoundProfileHessian

/-! The seed's one-sided Hessian is stable under the actual sound error.
The constant uses bounded finite-field derivatives and no inverse Mach factor. -/
noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem enthalpy_hessian_after_sound_error {c d : Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) (x : Space) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (c₀ : |c x| ≤ K) (c₁ : ‖gradient c x‖ ≤ K) (c₂ : ‖fderiv ℝ (gradient c) x‖ ≤ K)
    (d₀ : |d x| ≤ δ) (d₁ : ‖gradient d x‖ ≤ 3*δ) (d₂ : ‖fderiv ℝ (gradient d) x‖ ≤ 9*δ) :
    let H (f : Space → ℝ) := fderiv ℝ (gradient (fun y => (1-(f y)^2)/2)) x
    ‖H (c+d)-H c‖ ≤ (16*K+18)*δ ∧
    ∀ e : Space, ⟪H (c+d) e,e⟫_ℝ ≤ ⟪H c e,e⟫_ℝ+((16*K+18)*δ)*‖e‖^2 := by
  intro H
  have gc := (smooth_gradient hc).differentiable (by simp) x
  have gd := (smooth_gradient hd).differentiable (by simp) x
  have raw := enthalpy_hessian_perturbation (hc.differentiable (by simp)) (hd.differentiable (by simp)) gc gd
  let C := fderiv ℝ (gradient c) x
  let D := fderiv ℝ (gradient d) x
  let B₁ := -c x • D
  let B₂ := d x • (C+D)
  let B₃ := rankOne ℝ (gradient d x) (gradient c x)
  let B₄ := rankOne ℝ (gradient c x+gradient d x) (gradient d x)
  have eq : H (c+d)-H c = B₁-B₂-B₃-B₄ := by
    simpa only [H,Pi.add_apply,fderiv_add gc gd] using raw
  have u₁ : ‖D‖ ≤ 9 := d₂.trans (by linarith only [h₁])
  have u₂ : ‖gradient d x‖ ≤ 3 := d₁.trans (by linarith only [h₁])
  have op := (norm_add_le C D).trans (add_le_add c₂ u₁)
  have gr := (norm_add_le (gradient c x) (gradient d x)).trans (add_le_add c₁ u₂)
  have b₁ : ‖B₁‖ ≤ K*(9*δ) := by
    simpa only [B₁,norm_smul,Real.norm_eq_abs,abs_neg] using mul_le_mul c₀ d₂ (norm_nonneg D) hK
  have b₂ : ‖B₂‖ ≤ δ*(K+9) := by
    simpa only [B₂,norm_smul,Real.norm_eq_abs] using mul_le_mul d₀ op (norm_nonneg (C+D)) hδ
  have b₃ : ‖B₃‖ ≤ (3*δ)*K := by
    simpa only [B₃,norm_rankOne] using mul_le_mul d₁ c₁ (norm_nonneg _) (by positivity)
  have b₄ : ‖B₄‖ ≤ (K+3)*(3*δ) := by
    simpa only [B₄,norm_rankOne] using mul_le_mul gr d₁ (norm_nonneg _) (by positivity)
  have hH : ‖H (c+d)-H c‖ ≤ (16*K+18)*δ := calc
    _ = ‖B₁-B₂-B₃-B₄‖ := congrArg norm eq
    _ ≤ ‖B₁-B₂-B₃‖+‖B₄‖ := norm_sub_le _ _
    _ ≤ ‖B₁-B₂‖+‖B₃‖+‖B₄‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖B₁‖+‖B₂‖+‖B₃‖+‖B₄‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ K*(9*δ)+δ*(K+9)+(3*δ)*K+(K+3)*(3*δ) := add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄
    _ = _ := by ring
  refine ⟨hH,?_⟩
  intro e
  let A := H (c+d)-H c
  have diff : H (c+d) e = H c e+A e := congrArg (fun L : Space →L[ℝ] Space => L e)
    (show H (c+d) = H c+A by dsimp only [A]; abel)
  rw [diff,inner_add_left]
  apply add_le_add_right
  calc
    ⟪A e,e⟫_ℝ ≤ ‖A e‖*‖e‖ := real_inner_le_norm _ _
    _ ≤ (‖A‖*‖e‖)*‖e‖ := mul_le_mul_of_nonneg_right (A.le_opNorm e) (norm_nonneg _)
    _ = ‖A‖*‖e‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH (sq_nonneg _)

end ChaplyginBlowup.Seed
