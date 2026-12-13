import ChaplyginBlowup.RayHistoryAmplitudeBound
import ChaplyginBlowup.RayMovingPlaneProjection

/-! Actual coefficient differences in the ray amplitude equation. The
direction enters only through the normalized ray. This estimate supplies
the time-derivative part of the fixed-carrier history comparison. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

theorem amplitudeRhs_eq_normalized (M : Space →L[ℝ] Space) (m u : Space) :
    amplitudeRhs M m u = amplitudeRhs M (NormedSpace.normalize m) u := by
  by_cases hm : m = 0
  · simp [hm, NormedSpace.normalize, amplitudeRhs]
  have hn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  rw [amplitudeRhs, amplitudeRhs, NormedSpace.norm_normalize hm, one_pow, div_one]
  simp only [NormedSpace.normalize, real_inner_smul_left, smul_smul]
  congr 1
  congr 1
  field_simp [hn]

theorem movingPlaneProjection_sub_norm_le {d e : Space}
    (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (w : Space) :
    ‖movingPlaneProjection d w-movingPlaneProjection e w‖ ≤ 2*‖d-e‖*‖w‖ := by
  have hEq : movingPlaneProjection d w-movingPlaneProjection e w =
      -(⟪d-e,w⟫ • d+⟪e,w⟫ • (d-e)) := by
    simp only [movingPlaneProjection_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hEq, norm_neg]
  calc
    _ ≤ ‖⟪d-e,w⟫ • d‖+‖⟪e,w⟫ • (d-e)‖ := norm_add_le _ _
    _ = |⟪d-e,w⟫| + |⟪e,w⟫| * ‖d-e‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hd, mul_one]
    _ ≤ ‖d-e‖*‖w‖+‖w‖*‖d-e‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (mul_le_mul_of_nonneg_right
        (by simpa only [he, one_mul] using abs_real_inner_le_norm e w) (norm_nonneg _))
    _ = _ := by ring

private theorem amplitudeRhs_sub_input (M : Space →L[ℝ] Space) (m u v : Space) :
    amplitudeRhs M m (u-v) = amplitudeRhs M m u-amplitudeRhs M m v := by
  simp only [amplitudeRhs, map_sub, inner_sub_right, mul_sub, sub_div, sub_smul]
  abel

private theorem amplitudeRhs_sub_matrix (M N : Space →L[ℝ] Space) (m u : Space) :
    amplitudeRhs (M-N) m u = amplitudeRhs M m u-amplitudeRhs N m u := by
  simp only [amplitudeRhs, sub_apply, inner_sub_right, mul_sub, sub_div, sub_smul]
  abel

theorem amplitudeRhs_sub_unit_ray_norm_le (M : Space →L[ℝ] Space)
    {d e : Space} (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (u : Space) :
    ‖amplitudeRhs M d u-amplitudeRhs M e u‖ ≤ 4*‖d-e‖*‖M u‖ := by
  have hEq : amplitudeRhs M d u-amplitudeRhs M e u =
      (-2:ℝ) • (movingPlaneProjection d (M u)-movingPlaneProjection e (M u)) := by
    simp only [amplitudeRhs, hd, he, one_pow, div_one, movingPlaneProjection_apply]
    module
  rw [hEq, norm_smul, Real.norm_eq_abs, show |(-2:ℝ)| = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left (movingPlaneProjection_sub_norm_le hd he (M u))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The derivative difference of two actual histories has one amplitude
difference, one matrix difference, and one normalized-ray difference. -/
theorem amplitudeRhs_sub_norm_le (M N : Space →L[ℝ] Space)
    {m n : Space} (hm : m ≠ 0) (hn : n ≠ 0) (u v : Space) :
    ‖amplitudeRhs M m u-amplitudeRhs N n v‖ ≤
      ‖M‖*‖u-v‖+
        (‖M-N‖+4*‖N‖*‖NormedSpace.normalize m-NormedSpace.normalize n‖)*‖v‖ := by
  have hEq : amplitudeRhs M m u-amplitudeRhs N n v =
      amplitudeRhs M m (u-v)+amplitudeRhs (M-N) m v+
        (amplitudeRhs N m v-amplitudeRhs N n v) := by
    rw [amplitudeRhs_sub_input, amplitudeRhs_sub_matrix]
    abel
  have hRay : ‖amplitudeRhs N m v-amplitudeRhs N n v‖ ≤
      4*‖NormedSpace.normalize m-NormedSpace.normalize n‖*(‖N‖*‖v‖) := by
    rw [amplitudeRhs_eq_normalized N m v, amplitudeRhs_eq_normalized N n v]
    exact (amplitudeRhs_sub_unit_ray_norm_le N (NormedSpace.norm_normalize hm)
      (NormedSpace.norm_normalize hn) v).trans
        (mul_le_mul_of_nonneg_left (N.le_opNorm v) (by positivity))
  rw [hEq]
  calc
    _ ≤ (‖amplitudeRhs M m (u-v)‖+‖amplitudeRhs (M-N) m v‖)+
        ‖amplitudeRhs N m v-amplitudeRhs N n v‖ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖M‖*‖u-v‖+‖M-N‖*‖v‖)+
        4*‖NormedSpace.normalize m-NormedSpace.normalize n‖*(‖N‖*‖v‖) := by
      rw [amplitudeRhs_norm, amplitudeRhs_norm]
      exact add_le_add (add_le_add (M.le_opNorm _) ((M-N).le_opNorm _)) hRay
    _ = _ := by ring

end ChaplyginBlowup.Ray
