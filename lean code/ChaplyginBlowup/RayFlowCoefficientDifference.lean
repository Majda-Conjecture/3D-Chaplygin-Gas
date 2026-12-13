import ChaplyginBlowup.RayFromParticleFlow
import ChaplyginBlowup.RayAmplitudeDifference

/-! Polynomial coefficient differences for the actual inverse-transpose
ray. The normalized-ray estimate is independent of the size of its label
covector and uses the same forward flow differential. -/

noncomputable section
open Set ContinuousLinearMap
namespace ChaplyginBlowup.Ray

theorem normalized_difference_le_of_relative {x y : Space}
    (hx : x ≠ 0) (hy : y ≠ 0) {D : ℝ}
    (h : ‖x-y‖ ≤ D*‖y‖) :
    ‖NormedSpace.normalize x-NormedSpace.normalize y‖ ≤ 2*D := by
  have he : ‖y‖ • (NormedSpace.normalize x-NormedSpace.normalize y) =
      (‖y‖-‖x‖) • NormedSpace.normalize x+(x-y) := by
    rw [smul_sub,sub_smul,NormedSpace.norm_smul_normalize,NormedSpace.norm_smul_normalize]
    abel
  have hN : ‖y‖*‖NormedSpace.normalize x-NormedSpace.normalize y‖ ≤ ‖y‖*(2*D) := by
    calc
      _ = ‖‖y‖ • (NormedSpace.normalize x-NormedSpace.normalize y)‖ := by
        rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ‖(‖y‖-‖x‖) • NormedSpace.normalize x‖+‖x-y‖ :=
        he ▸ norm_add_le _ _
      _ = |‖y‖-‖x‖|+‖x-y‖ := by
        rw [norm_smul,Real.norm_eq_abs,NormedSpace.norm_normalize hx,mul_one]
      _ ≤ ‖x-y‖+‖x-y‖ :=
        add_le_add (by simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x) le_rfl
      _ ≤ D*‖y‖+D*‖y‖ := add_le_add h h
      _ = _ := by ring
  exact le_of_mul_le_mul_left hN (norm_pos_iff.mpr hy)

/-- For two invertible flow matrices, normalize the actual inverse-transpose
covectors. The resulting bound has no inverse power of the covector size. -/
theorem inverse_transpose_normalized_difference_le
    (F G : Space →L[ℝ] Space) (hF : IsUnit F) (hG : IsUnit G)
    {m₀ : Space} (hm₀ : m₀ ≠ 0) :
    ‖NormedSpace.normalize ((Ring.inverse F).adjoint m₀)-
        NormedSpace.normalize ((Ring.inverse G).adjoint m₀)‖ ≤
      2*(‖Ring.inverse F‖*‖F-G‖) := by
  let x := (Ring.inverse F).adjoint m₀
  let y := (Ring.inverse G).adjoint m₀
  have hPull (A : Space →L[ℝ] Space) (hA : IsUnit A) :
      A.adjoint ((Ring.inverse A).adjoint m₀) = m₀ := by
    have h := congrArg (fun B : Space →L[ℝ] Space => B.adjoint m₀)
      (Ring.inverse_mul_cancel A hA)
    rw [mul_def,adjoint_comp,comp_apply,adjoint_one] at h
    exact h
  have hx : x ≠ 0 := by
    intro hx
    have h := hPull F hF
    change F.adjoint x = m₀ at h
    rw [hx,map_zero] at h
    exact hm₀ h.symm
  have hy : y ≠ 0 := by
    intro hy
    have h := hPull G hG
    change G.adjoint y = m₀ at h
    rw [hy,map_zero] at h
    exact hm₀ h.symm
  have hCancel : (Ring.inverse F).adjoint (F.adjoint y) = y := by
    have h := congrArg (fun B : Space →L[ℝ] Space => B.adjoint y)
      (Ring.mul_inverse_cancel F hF)
    rw [mul_def,adjoint_comp,comp_apply,adjoint_one] at h
    exact h
  have he : (Ring.inverse F).adjoint ((G-F).adjoint y) = x-y := by
    rw [map_sub,sub_apply,map_sub,hPull G hG,hCancel]
  apply normalized_difference_le_of_relative hx hy
  calc
    ‖x-y‖ = ‖(Ring.inverse F).adjoint ((G-F).adjoint y)‖ := congrArg norm he.symm
    _ ≤ ‖(Ring.inverse F).adjoint‖*‖(G-F).adjoint y‖ := (Ring.inverse F).adjoint.le_opNorm _
    _ ≤ ‖(Ring.inverse F).adjoint‖*(‖(G-F).adjoint‖*‖y‖) :=
      mul_le_mul_of_nonneg_left ((G-F).adjoint.le_opNorm y) (norm_nonneg _)
    _ = (‖Ring.inverse F‖*‖F-G‖)*‖y‖ := by
      rw [adjoint.norm_map,adjoint.norm_map,norm_sub_rev]
      ring

/-- Recover the matrix difference from the forward matrix and its actual
time derivative M F. This avoids assuming a separate label bound for M. -/
theorem matrix_difference_le_of_forward_difference
    (F G M N : Space →L[ℝ] Space) (hF : IsUnit F) {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hInv : ‖Ring.inverse F‖ ≤ B) (hN : ‖N‖ ≤ B)
    (hDiff : ‖F-G‖ ≤ δ) (hDt : ‖M*F-N*G‖ ≤ δ) :
    ‖M-N‖ ≤ (1+B)*B*δ := by
  have he : M-N = ((M*F-N*G)-N*(F-G))*Ring.inverse F := by
    rw [mul_sub,sub_sub_sub_cancel_right,← sub_mul,mul_assoc,Ring.mul_inverse_cancel F hF,mul_one]
  rw [he]
  calc
    _ ≤ ‖(M*F-N*G)-N*(F-G)‖*‖Ring.inverse F‖ := norm_mul_le _ _
    _ ≤ (‖M*F-N*G‖+‖N*(F-G)‖)*‖Ring.inverse F‖ :=
      mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ (δ+B*δ)*B := by
      apply mul_le_mul
      · exact add_le_add hDt ((norm_mul_le _ _).trans (mul_le_mul hN hDiff (norm_nonneg _) hB))
      · exact hInv
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

end ChaplyginBlowup.Ray
