import ChaplyginBlowup.SpaceTimeConvolution

/-! The commutator of mollification with multiplication by a variable coefficient. Allowing values in the bounded linear operators covers both acoustic fluxes. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff NNReal
namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem mollify_const_map (L : E →L[ℝ] F) {κ : SpaceTime → ℝ} (hκ : Continuous κ) (hK : HasCompactSupport κ)
    {u : SpaceTime → E} (hu : LocallyIntegrable u volume) (z : SpaceTime) :
    mollify κ (fun w => L (u w)) z = L (mollify κ u z) := by
  have h := L.integral_comp_comm (mollify_integrable hκ hK hu z)
  change (∫ w, κ (z-w) • L (u w)) = L (∫ w, κ (z-w) • u w)
  simpa only [map_smul] using h

def mollificationError (κ : SpaceTime → ℝ) (a : SpaceTime → E →L[ℝ] F) (u : SpaceTime → E) (z : SpaceTime) :=
  mollify κ (fun w => a w (u w)) z - a z (mollify κ u z)

theorem mollificationError_integral {κ : SpaceTime → ℝ} (hκ : Continuous κ) (hK : HasCompactSupport κ)
    (a : SpaceTime → E →L[ℝ] F) {u : SpaceTime → E} (hu : LocallyIntegrable u volume)
    (hau : LocallyIntegrable (fun w => a w (u w)) volume) (z : SpaceTime) :
    mollificationError κ a u z = ∫ w, κ (z-w) • ((a w-a z) (u w)) := by
  have m₁ := mollify_integrable hκ hK hau z
  have m₂ := (a z).integrable_comp (mollify_integrable hκ hK hu z)
  have h := (a z).integral_comp_comm (mollify_integrable hκ hK hu z)
  change (∫ w, κ (z-w) • a w (u w)) - a z (∫ w, κ (z-w) • u w) = _
  rw [← h,← integral_sub m₁ m₂]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by simp only [map_smul,sub_apply,smul_sub]

theorem fderiv_mollificationError {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E} (hu : LocallyIntegrable u volume)
    (hau : LocallyIntegrable (fun w => a w (u w)) volume) (z d : SpaceTime) (ha : DifferentiableAt ℝ a z) :
    fderiv ℝ (mollificationError κ a u) z d =
      mollificationError (fun y => fderiv ℝ κ y d) a u z - (fderiv ℝ a z d) (mollify κ u z) := by
  have m := (smooth_mollify hκ hK hu).differentiable (by simp) z
  have m' := (smooth_mollify hκ hK hau).differentiable (by simp) z
  change fderiv ℝ (fun w => mollify κ (fun y => a y (u y)) w - a w (mollify κ u w)) z d = _
  rw [fderiv_fun_sub m' (ha.clm_apply m),sub_apply,fderiv_clm_apply ha m]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [fderiv_mollify hκ hK hu,fderiv_mollify hκ hK hau]
  change _ = ((_ - _) - _)
  simp only [mollify,MeasureTheory.convolution_def,
    ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply]
  abel

/-- The coefficient difference is needed only at points sampled by the kernel. -/
theorem mollificationError_bound {κ : SpaceTime → ℝ} (hκ : Continuous κ) (hK : HasCompactSupport κ)
    {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E} (hu : LocallyIntegrable u volume)
    (hau : LocallyIntegrable (fun w => a w (u w)) volume) (z : SpaceTime) (L : ℝ≥0)
    (ha : ∀ w, κ (z-w) ≠ 0 → ‖a w-a z‖ ≤ L*‖z-w‖) :
    ‖mollificationError κ a u z‖ ≤ ∫ w, (‖κ (z-w)‖ * (L*‖z-w‖)) * ‖u w‖ := by
  have mn : LocallyIntegrable (fun w => ‖u w‖) volume := by
    intro w
    obtain ⟨s,hs,hi⟩ := hu w
    exact ⟨s,hs,hi.norm⟩
  let k (y : SpaceTime) := ‖κ y‖ * ((L:ℝ)*‖y‖)
  have mk : Integrable (fun w => k (z-w) * ‖u w‖) volume := mollify_integrable
    (hκ.norm.mul (continuous_const.mul continuous_norm)) hK.norm.mul_right mn z
  rw [mollificationError_integral hκ hK a hu hau]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) mk (Eventually.of_forall fun w => ?_))
  by_cases hk : κ (z-w) = 0
  · simp [hk]
  · change ‖κ (z-w) • ((a w-a z) (u w))‖ ≤ (‖κ (z-w)‖ * ((L:ℝ)*‖z-w‖)) * ‖u w‖
    rw [norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((a w-a z).le_opNorm (u w)).trans
      (mul_le_mul_of_nonneg_right (ha w hk) (norm_nonneg _))) (norm_nonneg _)

theorem fderiv_mollificationError_bound {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {a : SpaceTime → E →L[ℝ] F} {u : SpaceTime → E} (hu : LocallyIntegrable u volume)
    (hau : LocallyIntegrable (fun w => a w (u w)) volume) (z d : SpaceTime) (ha : DifferentiableAt ℝ a z)
    (L : ℝ≥0) (hb : ∀ w, fderiv ℝ κ (z-w) d ≠ 0 → ‖a w-a z‖ ≤ L*‖z-w‖) :
    ‖fderiv ℝ (mollificationError κ a u) z d‖ ≤
      (∫ w, (‖fderiv ℝ κ (z-w) d‖*(L*‖z-w‖))*‖u w‖) +
      ‖fderiv ℝ a z d‖*‖mollify κ u z‖ := by
  rw [fderiv_mollificationError hκ hK hu hau z d ha]
  exact (norm_sub_le _ _).trans (add_le_add
    (mollificationError_bound ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hK.fderiv_apply ℝ d) hu hau z L hb)
    ((fderiv ℝ a z d).le_opNorm _))

end ChaplyginBlowup.Acoustic
