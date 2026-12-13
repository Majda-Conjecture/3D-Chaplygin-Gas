import ChaplyginBlowup.AcousticLocalization
import ChaplyginBlowup.ExteriorCutoff

/-! The commutator with the spatial cutoff involves at most first derivatives of the potential and the background coefficients. -/
noncomputable section
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic

private theorem divergence_bound (v : Space → Space) (x : Space) :
    |divergence v x| ≤ 3 * ‖fderiv ℝ v x‖ := by
  unfold divergence
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, ‖fderiv ℝ v x‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
      exact (PiLp.norm_apply_le ((fderiv ℝ v x) (axis i)) i).trans
        (by simpa only [hn,mul_one] using (fderiv ℝ v x).le_opNorm (axis i))
    _ = _ := by simp

private theorem gradient_inner_bound {v g : Space → Space} {x : Space}
    (hv : DifferentiableAt ℝ v x) (hg : DifferentiableAt ℝ g x) :
    ‖gradient (fun y => ⟪v y,g y⟫) x‖ ≤ ‖v x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ v x‖ * ‖g x‖ := by
  change ‖(InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (fun y => ⟪v y,g y⟫) x)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [fderiv_inner_apply (𝕜 := ℝ) hv hg]
  calc
    _ ≤ ‖⟪v x,fderiv ℝ g x w⟫‖ + ‖⟪fderiv ℝ v x w,g x⟫‖ := norm_add_le _ _
    _ ≤ ‖v x‖ * (‖fderiv ℝ g x‖ * ‖w‖) + (‖fderiv ℝ v x‖ * ‖w‖) * ‖g x‖ := by
      exact add_le_add ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left
        ((fderiv ℝ g x).le_opNorm w) (norm_nonneg _)))
        ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ v x).le_opNorm w) (norm_nonneg _)))
    _ = _ := by ring

/-- Scalar pressure error corresponding to the expanded divergence of the cutoff flux. -/
def pressureCutError (χ a : Space → ℝ) (p u : ℝ) (v q : Space) (x : Space) : ℝ :=
  p * ⟪gradient χ x,v⟫ - 2 * a x * ⟪gradient χ x,q⟫ -
    u * (fderiv ℝ a x (gradient χ x) + a x * divergence (gradient χ) x)

theorem pressureCutError_eq {c p ψ G : SpaceTime → ℝ} {v : SpaceTime → Space} {χ : Space → ℝ}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (x : Space) :
    cutPressureSource χ c p ψ G v (t,x) - χ x * G (t,x) =
      pressureCutError χ (fun y => (c (t,y))⁻¹) (p (t,x)) (ψ (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) x :=
  cutPressureSource_expanded hc hc₀ hψ hχ t x

theorem pressureCutError_bound (χ a : Space → ℝ) (p u : ℝ) (v q : Space) (x : Space) :
    |pressureCutError χ a p u v q x| ≤ |p| * (‖v‖*‖gradient χ x‖) +
      2*|a x| * ‖q‖*‖gradient χ x‖ +
      |u| * (‖fderiv ℝ a x‖*‖gradient χ x‖ + 3*|a x| * ‖fderiv ℝ (gradient χ) x‖) := by
  let g := gradient χ x
  have pair (w : Space) : |⟪g,w⟫| ≤ ‖w‖*‖g‖ := (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)
  have hdiv := divergence_bound (gradient χ) x
  have h₁ : |p * ⟪g,v⟫| ≤ |p| * (‖v‖*‖g‖) := by rw [abs_mul]; gcongr; exact pair v
  have h₂ : |2*a x*⟪g,q⟫| ≤ 2*|a x| * ‖q‖*‖g‖ := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),mul_assoc (2*|a x|)]
    exact mul_le_mul_of_nonneg_left (pair q) (by positivity)
  have h₃ : |fderiv ℝ a x g + a x * divergence (gradient χ) x| ≤
      ‖fderiv ℝ a x‖*‖g‖ + 3*|a x| * ‖fderiv ℝ (gradient χ) x‖ := by
    refine (abs_add_le _ _).trans (add_le_add ((fderiv ℝ a x).le_opNorm g) ?_)
    rw [abs_mul,show 3*|a x| * ‖fderiv ℝ (gradient χ) x‖ = |a x| * (3*‖fderiv ℝ (gradient χ) x‖) by ring]
    exact mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)
  unfold pressureCutError
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)

/-- The potential source correction is differentiated once, as required by the source norms. -/
theorem potentialCutError_bound (χ : Space → ℝ) {u : Space → ℝ} {v : Space → Space} {x : Space}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hχ : ContDiff ℝ ∞ χ) :
    ‖gradient (fun y => u y * ⟪v y,gradient χ y⟫) x‖ ≤
      ‖gradient u x‖*(‖v x‖*‖gradient χ x‖) +
      |u x| * (‖v x‖*‖fderiv ℝ (gradient χ) x‖ + ‖fderiv ℝ v x‖*‖gradient χ x‖) := by
  have hg := (smooth_gradient hχ).differentiable (by simp) x
  rw [gradient_product hu (hv.inner ℝ hg),add_comm (‖gradient u x‖*_)]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (gradient_inner_bound hv hg) (abs_nonneg _))
    ((mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)).trans_eq (mul_comm _ _))

end ChaplyginBlowup.Acoustic
