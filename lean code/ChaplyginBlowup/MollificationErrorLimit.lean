import ChaplyginBlowup.AcousticMollification
import ChaplyginBlowup.MollifierLpBounds

/-! For bounded variable coefficients, the zeroth-order convolution error tends to zero in L². For smooth compactly supported inputs the first-order error splits into two zeroth-order errors. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff
namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
theorem continuous_mollificationError {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {a : SpaceTime → E →L[ℝ] F} (ha : Continuous a) {u : SpaceTime → E}
    (hu : LocallyIntegrable u volume) (hau : LocallyIntegrable (fun x => a x (u x)) volume) :
    Continuous (mollificationError κ a u) :=
  (smooth_mollify hκ hK hau).continuous.sub (ha.clm_apply (smooth_mollify hκ hK hu).continuous)

theorem mollificationError_l2_zero {a : SpaceTime → E →L[ℝ] F} (ha : Continuous a)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, ‖a z‖ ≤ M) {u : SpaceTime → E} (hu : MemLp u 2 volume) :
    Tendsto (fun n => eLpNorm (mollificationError (smoothingKernel n) a u) 2 volume) atTop (𝓝 0) := by
  let au := fun z => a z (u z)
  have hau : MemLp au 2 volume := field_action_memLp ha hu hM hb
  let X (n : ℕ) := fun z => mollify (smoothingKernel n) au z-au z
  let Y (n : ℕ) := fun z => mollify (smoothingKernel n) u z-u z
  have hlim : Tendsto (fun n => eLpNorm (X n) 2 volume + ENNReal.ofReal M * eLpNorm (Y n) 2 volume)
      atTop (𝓝 0) := by
    have h₁ := mollify_l2_zero hau
    have h₂ := ((ENNReal.continuous_const_mul (ENNReal.ofReal_ne_top (r := M))).tendsto _).comp (mollify_l2_zero hu)
    simpa only [Function.comp_def,mul_zero,add_zero] using h₁.add h₂
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  obtain ⟨hd,hK,_⟩ := smoothingKernel_properties n
  have mX : AEStronglyMeasurable (X n) volume := (smooth_mollify hd hK (hau.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable.sub hau.1
  have mY : AEStronglyMeasurable (Y n) volume := (smooth_mollify hd hK (hu.locallyIntegrable (by norm_num))).continuous.aestronglyMeasurable.sub hu.1
  have app : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have mB : AEStronglyMeasurable (fun z => a z (Y n z)) volume := app.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk mY)
  have eqn : mollificationError (smoothingKernel n) a u = X n - fun z => a z (Y n z) := by
    funext z
    simp only [X,Y,mollificationError,Pi.sub_apply,map_sub,au]
    abel
  rw [eqn]
  exact (eLpNorm_sub_le mX mB (by norm_num)).trans (add_le_add le_rfl (field_action_l2_bound a (Y n) hM hb))

omit [CompleteSpace E] [CompleteSpace F] in
/-- If the input is smooth and compact, differentiation commutes with the convolution
on that input. The derivative error is the sum of the two product-rule errors. -/
theorem fderiv_error_on_smooth {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {a : SpaceTime → E →L[ℝ] F} (ha : ContDiff ℝ 1 a) {u : SpaceTime → E}
    (hu : ContDiff ℝ 1 u) (huK : HasCompactSupport u) (z d : SpaceTime) :
    fderiv ℝ (mollificationError κ a u) z d =
      mollificationError κ a (fun y => fderiv ℝ u y d) z +
      mollificationError κ (fun y => fderiv ℝ a y d) u z := by
  let au := fun w => a w (u w)
  have hau : ContDiff ℝ 1 au := ha.clm_apply hu
  have support : Function.support au ⊆ Function.support u := by
    intro w hw hz
    exact hw (show au w = 0 from by change a w (u w) = 0; rw [hz,map_zero])
  have hauK : HasCompactSupport au := huK.of_isClosed_subset (isClosed_tsupport _) (closure_mono support)
  let A := fun w => a w (fderiv ℝ u w d)
  let B := fun w => (fderiv ℝ a w d) (u w)
  have hdU : Continuous (fun w => fderiv ℝ u w d) := (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdA : Continuous (fun w => fderiv ℝ a w d) := (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have mA : LocallyIntegrable A volume := (ha.continuous.clm_apply hdU).locallyIntegrable
  have mB : LocallyIntegrable B volume := (hdA.clm_apply hu.continuous).locallyIntegrable
  have he : (fun w => fderiv ℝ au w d) = fun w => A w+B w := by
    funext w
    exact congrArg (fun L : SpaceTime →L[ℝ] F => L d) (fderiv_clm_apply (ha.differentiable one_ne_zero w) (hu.differentiable one_ne_zero w))
  have mu := (smooth_mollify hκ hK hu.continuous.locallyIntegrable).differentiable (by simp) z
  have mau := (smooth_mollify hκ hK hau.continuous.locallyIntegrable).differentiable (by simp) z
  have da := ha.differentiable one_ne_zero z
  change fderiv ℝ (fun w => mollify κ au w-a w (mollify κ u w)) z d = _
  rw [fderiv_fun_sub mau (da.clm_apply mu),sub_apply,fderiv_clm_apply da mu,add_apply]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  rw [fderiv_mollify_input hκ.continuous.locallyIntegrable hau hauK,
    fderiv_mollify_input hκ.continuous.locallyIntegrable hu huK,he,mollify_add hκ.continuous hK mA mB]
  change mollify κ A z + mollify κ B z - (_ + _) = (mollify κ A z-_) + (mollify κ B z-_)
  abel

theorem fderiv_error_smooth_l2_zero {a : SpaceTime → E →L[ℝ] F} (ha : ContDiff ℝ 1 a)
    {L : ℝ≥0} (hLip : LipschitzWith L a) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, ‖a z‖ ≤ M)
    {g : SpaceTime → E} (hg : ContDiff ℝ 1 g) (hK : HasCompactSupport g) (d : SpaceTime) :
    Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (mollificationError (smoothingKernel n) a g) z d) 2 volume)
      atTop (𝓝 0) := by
  let b := fun w => fderiv ℝ a w d
  let v := fun w => fderiv ℝ g w d
  have hc : Continuous b := (ha.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvc : Continuous v := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb' (z) : ‖b z‖ ≤ (L:ℝ)*‖d‖ := ((fderiv ℝ a z).le_opNorm d).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _))
  have hP : 0 ≤ (L:ℝ)*‖d‖ := by positivity
  have mg : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hK
  have mv : MemLp v 2 volume := hvc.memLp_of_hasCompactSupport (hK.fderiv_apply ℝ d)
  have h₁ := mollificationError_l2_zero ha.continuous hM hb mv
  have h₂ := mollificationError_l2_zero hc hP hb' mg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => eLpNorm (mollificationError (smoothingKernel n) a v) 2 volume +
      eLpNorm (mollificationError (smoothingKernel n) b g) 2 volume) atTop (𝓝 0) by simpa only [add_zero] using h₁.add h₂)
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  obtain ⟨hd,hκ,_⟩ := smoothingKernel_properties n
  have m₁ := (continuous_mollificationError hd hκ ha.continuous hvc.locallyIntegrable
    (ha.continuous.clm_apply hvc).locallyIntegrable).aestronglyMeasurable (μ := (volume : Measure SpaceTime))
  have m₂ := (continuous_mollificationError hd hκ hc hg.continuous.locallyIntegrable
    (hc.clm_apply hg.continuous).locallyIntegrable).aestronglyMeasurable (μ := (volume : Measure SpaceTime))
  have e : (fun z => fderiv ℝ (mollificationError (smoothingKernel n) a g) z d) =
      mollificationError (smoothingKernel n) a v + mollificationError (smoothingKernel n) b g :=
    funext (fun z => fderiv_error_on_smooth hd hκ ha hg hK z d)
  rw [e]
  exact eLpNorm_add_le m₁ m₂ (by norm_num)

end ChaplyginBlowup.Acoustic
