import ChaplyginBlowup.MollificationL2
import ChaplyginBlowup.MollificationCommutator
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Contraction under convolution in L², multiplication by bounded coefficients, and density of smooth compactly supported fields. -/
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ENNReal NNReal ContDiff Convolution
namespace ChaplyginBlowup.Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem mollify_l2_le (φ : ContDiffBump (0 : SpaceTime)) {u : SpaceTime → E} (hu : MemLp u 2 volume) :
    eLpNorm (mollify (φ.normed volume) u) 2 volume ≤ eLpNorm u 2 volume := by
  let v := hu.1.mk u
  have he : u =ᵐ[volume] v := hu.1.ae_eq_mk
  have mv : StronglyMeasurable v := hu.1.stronglyMeasurable_mk
  rw [mollify_congr_ae _ he,eLpNorm_congr_ae he]
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2:ℝ))).mp
  simp only [ENNReal.rpow_two]
  let F' (z : SpaceTime × SpaceTime) := v (z.1-z.2)
  have m : StronglyMeasurable F' := mv.comp_measurable (measurable_fst.sub measurable_snd)
  have hid : mollify (φ.normed volume) v = (fun x => ∫ y, F' (x,y) ∂bumpMeasure φ) :=
    funext (mollify_as_average φ v)
  rw [hid]
  refine (average_l2_sq_le F' m.aestronglyMeasurable).trans_eq ?_
  have tr (y : SpaceTime) : eLpNorm (fun x => F' (x,y)) 2 volume = eLpNorm v 2 volume :=
    eLpNorm_comp_measurePreserving mv.aestronglyMeasurable (measurePreserving_sub_right volume y)
  simp only [tr,lintegral_const,measure_univ,mul_one]

omit [CompleteSpace E] in
theorem mollify_norm_le (φ : ContDiffBump (0 : SpaceTime)) (u : SpaceTime → E) (z : SpaceTime) :
    ‖mollify (φ.normed volume) u z‖ ≤ mollify (φ.normed volume) (fun w => ‖u w‖) z := by
  change ‖∫ w, φ.normed volume (z-w) • u w‖ ≤ ∫ w, φ.normed volume (z-w) * ‖u w‖
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Eventually.of_forall fun w => by
    change ‖φ.normed volume (z-w) • u w‖ = _
    rw [norm_smul,Real.norm_of_nonneg (φ.nonneg_normed _)])

omit [CompleteSpace E] [CompleteSpace F] in
theorem field_action_l2_bound (a : SpaceTime → E →L[ℝ] F) (u : SpaceTime → E) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖a z‖ ≤ M) :
    eLpNorm (fun z => a z (u z)) 2 volume ≤ ENNReal.ofReal M * eLpNorm u 2 volume := by
  have eq : eLpNorm (M • u) 2 volume = ENNReal.ofReal M * eLpNorm u 2 volume := by
    rw [eLpNorm_const_smul,Real.enorm_of_nonneg hM]
  apply le_trans _ eq.le
  apply eLpNorm_mono
  intro z
  change ‖a z (u z)‖ ≤ ‖M • u z‖
  rw [norm_smul,Real.norm_of_nonneg hM]
  exact ((a z).le_opNorm (u z)).trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))

omit [CompleteSpace E] [CompleteSpace F] in
theorem field_action_memLp {a : SpaceTime → E →L[ℝ] F} (ha : Continuous a) {u : SpaceTime → E}
    (hu : MemLp u 2 volume) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ z, ‖a z‖ ≤ M) :
    MemLp (fun z => a z (u z)) 2 volume := by
  have app : Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  exact ⟨app.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk hu.1),
    (field_action_l2_bound a u hM hb).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩

/-- Sequential smooth compact approximation in the physical space-time L² norm. -/
theorem smooth_compact_l2_approx {u : SpaceTime → E} (hu : MemLp u 2 volume) :
    ∃ g : ℕ → SpaceTime → E, (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      Tendsto (fun n => eLpNorm (u-g n) 2 volume) atTop (𝓝 0) := by
  let r (n : ℕ) := ENNReal.ofReal (smoothingRadius n)
  have hr (n : ℕ) : 0 < r n := ENNReal.ofReal_pos.mpr (smoothingRadius_pos n)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa only [r,Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp smoothingRadius_zero
  choose v hK hv hcv hmv using (fun n : ℕ => hu.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (hr n).ne')
  have hin (n : ℕ) : ∃ m, eLpNorm (v n - mollify (smoothingKernel m) (v n)) 2 volume ≤ r n := by
    have H := (tendsto_order.mp (mollify_l2_zero (hmv n))).2 (r n) (hr n)
    obtain ⟨m,hm⟩ := H.exists
    refine ⟨m,?_⟩
    have e : eLpNorm (v n - mollify (smoothingKernel m) (v n)) 2 volume =
        eLpNorm (fun x => mollify (smoothingKernel m) (v n) x-v n x) 2 volume := by
      apply eLpNorm_congr_norm_ae
      exact Eventually.of_forall fun x => norm_sub_rev _ _
    exact e.le.trans hm.le
  choose k hk using hin
  let g (n : ℕ) := mollify (smoothingKernel (k n)) (v n)
  have hs (n : ℕ) : ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n) := by
    obtain ⟨hd,hk',_⟩ := smoothingKernel_properties (k n)
    exact ⟨smooth_mollify hd hk' ((hmv n).locallyIntegrable (by norm_num)),(hK n).convolution _ hk'⟩
  refine ⟨g,hs,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (show Tendsto (fun n => r n+r n) atTop (𝓝 0) by simpa using hr0.add hr0)
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  have e : u-g n = (u-v n)+(v n-g n) := by abel
  rw [e]
  exact (eLpNorm_add_le (hu.1.sub (hmv n).1) ((hmv n).1.sub (hs n).1.continuous.aestronglyMeasurable) (by norm_num)).trans
    (add_le_add (hv n) (hk n))

omit [CompleteSpace E] in
theorem fderiv_mollify_input {κ : SpaceTime → ℝ} (hκ : LocallyIntegrable κ volume) {u : SpaceTime → E}
    (hu : ContDiff ℝ 1 u) (hK : HasCompactSupport u) (z d : SpaceTime) :
    fderiv ℝ (mollify κ u) z d = mollify κ (fun w => fderiv ℝ u w d) z := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
  rw [mollify_eq_kernel_first,mollify_eq_kernel_first]
  change fderiv ℝ (κ ⋆[L,volume] u) z d = _
  rw [(hK.hasFDerivAt_convolution_right L hκ hu z).fderiv]
  exact convolution_precompR_apply L hκ (hK.fderiv ℝ) (hu.continuous_fderiv one_ne_zero) z d

end ChaplyginBlowup.Acoustic
