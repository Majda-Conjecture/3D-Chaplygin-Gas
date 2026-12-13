import ChaplyginBlowup.MollifierScale
import ChaplyginBlowup.MollifierLpBounds

/-! Estimate the first derivative of the variable-coefficient convolution error in L², retaining both terms from differentiating the kernel and the product. The bound is uniform in the mollification scale. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff ENNReal NNReal
namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem commutator_pointwise {C : ℝ}
    (hmajor : ∀ (n : ℕ) (y d : SpaceTime), ‖fderiv ℝ (smoothingKernel n) y d‖ * ‖y‖ ≤
      C*‖d‖*(widerBump n).normed volume y)
    {a : SpaceTime → E →L[ℝ] F} {L : ℝ≥0} (hlip : LipschitzWith L a) {u : SpaceTime → E}
    (hu : MemLp u 2 volume) (hau : LocallyIntegrable (fun z => a z (u z)) volume)
    (n : ℕ) (z d : SpaceTime) (ha : DifferentiableAt ℝ a z) :
    let M := (L:ℝ)*‖d‖
    ‖fderiv ℝ (mollificationError (smoothingKernel n) a u) z d‖ ≤
      (C*M)*mollify ((widerBump n).normed volume) (fun w => ‖u w‖) z +
      M*mollify (smoothingKernel n) (fun w => ‖u w‖) z := by
  let M := (L:ℝ)*‖d‖
  let κ := smoothingKernel n
  let β := (widerBump n).normed volume
  have hM : 0 ≤ M := mul_nonneg L.coe_nonneg (norm_nonneg _)
  obtain ⟨hd,hK,_⟩ := smoothingKernel_properties n
  have hi := hu.locallyIntegrable (by norm_num)
  have hb (w : SpaceTime) (_ : fderiv ℝ κ (z-w) d ≠ 0) : ‖a w-a z‖ ≤ L*‖z-w‖ := by
    simpa only [dist_eq_norm_sub,norm_sub_rev w z] using hlip.dist_le_mul w z
  have h₁ := fderiv_mollificationError_bound hd hK hi hau z d ha L hb
  have mj : Integrable (fun w => β (z-w) * ‖u w‖) volume := mollify_integrable
    (widerBump n).continuous_normed (widerBump n).hasCompactSupport_normed (hu.norm.locallyIntegrable (by norm_num)) z
  have J : (∫ w, (‖fderiv ℝ κ (z-w) d‖*((L:ℝ)*‖z-w‖))*‖u w‖) ≤
      (C*M)*mollify β (fun w => ‖u w‖) z := by
    change _ ≤ (C*M)*(∫ w, β (z-w)*‖u w‖)
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun w => by positivity) (mj.const_mul _) (Eventually.of_forall fun w => ?_)
    calc
      _ = (‖fderiv ℝ κ (z-w) d‖ * ‖z-w‖) * ((L:ℝ)*‖u w‖) := by ring
      _ ≤ (C*‖d‖*β (z-w)) * ((L:ℝ)*‖u w‖) := mul_le_mul_of_nonneg_right (hmajor n (z-w) d) (by positivity)
      _ = _ := by dsimp [M]; ring
  have hD : ‖fderiv ℝ a z d‖ ≤ M := ((fderiv ℝ a z).le_opNorm d).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hlip) (norm_nonneg _))
  exact h₁.trans (add_le_add J (mul_le_mul hD (mollify_norm_le (smoothingBump n) u z) (norm_nonneg _) hM))

/-- No derivative of the L² field is used. The constant in the first derivative bound
is independent of the smoothing radius and of the coefficient and field. -/
theorem friedrichs_l2_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {a : SpaceTime → E →L[ℝ] F} {L : ℝ≥0}, LipschitzWith L a →
      Differentiable ℝ a → ∀ {u : SpaceTime → E}, MemLp u 2 volume →
      LocallyIntegrable (fun w => a w (u w)) volume → ∀ (n : ℕ) (d : SpaceTime),
      eLpNorm (fun z => fderiv ℝ (mollificationError (smoothingKernel n) a u) z d) 2 volume ≤
        ENNReal.ofReal (K*((L:ℝ)*‖d‖)) * eLpNorm u 2 volume := by
  obtain ⟨C,hC,hmajor⟩ := kernel_derivative_majorant
  refine ⟨C+1,by positivity,?_⟩
  intro a L hLip ha u hu hau n d
  let M := (L:ℝ)*‖d‖
  let A := mollify ((widerBump n).normed volume) (fun w => ‖u w‖)
  let B := mollify (smoothingKernel n) (fun w => ‖u w‖)
  have hM : 0 ≤ M := mul_nonneg L.coe_nonneg (norm_nonneg _)
  have hCM := mul_nonneg hC.le hM
  have hi := hu.norm.locallyIntegrable (by norm_num)
  have mA : AEStronglyMeasurable A volume := (smooth_mollify (widerBump n).contDiff_normed
    (widerBump n).hasCompactSupport_normed hi).continuous.aestronglyMeasurable
  have mB : AEStronglyMeasurable B volume := (smooth_mollify (smoothingBump n).contDiff_normed
    (smoothingBump n).hasCompactSupport_normed hi).continuous.aestronglyMeasurable
  have hA : eLpNorm A 2 volume ≤ eLpNorm u 2 volume := (mollify_l2_le (widerBump n) hu.norm).trans_eq (eLpNorm_norm _)
  have hB : eLpNorm B 2 volume ≤ eLpNorm u 2 volume := (mollify_l2_le (smoothingBump n) hu.norm).trans_eq (eLpNorm_norm _)
  have hsum := eLpNorm_add_le (p := (2:ℝ≥0∞)) (mA.const_smul (C*M)) (mB.const_smul M) (by norm_num)
  calc
    _ ≤ eLpNorm ((C*M) • A + M • B) 2 volume := by
      apply eLpNorm_mono
      intro z
      exact (commutator_pointwise hmajor hLip hu hau n z d (ha z)).trans (le_abs_self _)
    _ ≤ _ := hsum
    _ = ENNReal.ofReal (C*M)*eLpNorm A 2 volume + ENNReal.ofReal M*eLpNorm B 2 volume := by
      rw [eLpNorm_const_smul,eLpNorm_const_smul,Real.enorm_of_nonneg hCM,Real.enorm_of_nonneg hM]
    _ ≤ ENNReal.ofReal (C*M)*eLpNorm u 2 volume + ENNReal.ofReal M*eLpNorm u 2 volume :=
      add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hB _)
    _ = ENNReal.ofReal ((C+1)*M) * eLpNorm u 2 volume := by
      rw [← add_mul,← ENNReal.ofReal_add hCM hM]
      ring_nf

end ChaplyginBlowup.Acoustic
