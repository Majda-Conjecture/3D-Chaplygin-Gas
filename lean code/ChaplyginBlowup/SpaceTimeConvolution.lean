import ChaplyginBlowup.AcousticWeakLocalization
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Group.Measure

/-! Differentiate a spacetime convolution by differentiating its smooth compactly supported kernel. The flux need only be locally integrable. -/
noncomputable section
open MeasureTheory Set ContinuousLinearMap
open scoped ContDiff Convolution RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

instance spaceTimeVolumeHaar : (volume : Measure SpaceTime).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convolution with a scalar space-time kernel; the differentiated variable is the observation point. -/
def mollify (κ : SpaceTime → ℝ) (u : SpaceTime → E) : SpaceTime → E :=
  u ⋆[(lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip, volume] κ

theorem mollify_integrable {κ : SpaceTime → ℝ} (hκ : Continuous κ) (hK : HasCompactSupport κ)
    {u : SpaceTime → E} (hu : LocallyIntegrable u volume) (z : SpaceTime) :
    Integrable (fun w => κ (z-w) • u w) volume :=
  hK.convolutionExists_right (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip hu hκ z

theorem smooth_mollify {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {u : SpaceTime → E} (hu : LocallyIntegrable u volume) : ContDiff ℝ ∞ (mollify κ u) :=
  hK.contDiff_convolution_right _ hu hκ

theorem fderiv_mollify [CompleteSpace E] {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {u : SpaceTime → E} (hu : LocallyIntegrable u volume) (z d : SpaceTime) :
    fderiv ℝ (mollify κ u) z d = ∫ w, fderiv ℝ κ (z-w) d • u w := by
  let L := (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
  change fderiv ℝ (u ⋆[L, volume] κ) z d = _
  have h1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  have h : HasFDerivAt (u ⋆[L,volume] κ) ((u ⋆[L.precompR SpaceTime,volume] fderiv ℝ κ) z) z :=
    hK.hasFDerivAt_convolution_right L hu h1 z
  rw [h.fderiv]
  exact convolution_precompR_apply L hu (hK.fderiv ℝ) (hκ.continuous_fderiv (by simp)) z d

theorem spatialGradient_inner {u : SpaceTime → ℝ} {z : SpaceTime} (hu : DifferentiableAt ℝ u z)
    (e : Space) : ⟪spatialGradient u z,e⟫ = fderiv ℝ u z (0,e) := by
  obtain ⟨t,x⟩ := z
  have h : HasFDerivAt (fun y : Space => u (t,y))
      ((fderiv ℝ u (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    hu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [spatialGradient_slice hu,inner_gradient_left,h.fderiv]
  rfl

theorem fderiv_reflect_kernel {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (z w d : SpaceTime) :
    fderiv ℝ (fun y : SpaceTime => κ (z-y)) w d = -fderiv ℝ κ (z-w) d := by
  have h := ((hκ.differentiable (by simp) (z-w)).hasFDerivAt).comp w
    ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub z)
  change HasFDerivAt (fun y : SpaceTime => κ (z-y)) _ w at h
  rw [h.fderiv]
  simp

theorem spatialGradient_reflect_kernel {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (z w : SpaceTime) :
    spatialGradient (fun y : SpaceTime => κ (z-y)) w = -spatialGradient κ (z-w) := by
  apply ext_inner_right ℝ
  intro e
  have hr : ContDiff ℝ ∞ (fun y : SpaceTime => κ (z-y)) := hκ.comp (contDiff_const.sub contDiff_id)
  rw [spatialGradient_inner (hr.differentiable (by simp) w),
    inner_neg_left,spatialGradient_inner (hκ.differentiable (by simp) (z-w)),fderiv_reflect_kernel hκ]

private theorem kernel_coord (κ : SpaceTime → ℝ) (hκ : ContDiff ℝ ∞ κ) (z : SpaceTime) (i : Fin 3) :
    fderiv ℝ κ z (0,axis i) = spatialGradient κ z i := by
  rw [← spatialGradient_inner (hκ.differentiable (by simp) z)]
  change ⟪spatialGradient κ z,EuclideanSpace.single i (1:ℝ)⟫ = _
  simp [EuclideanSpace.inner_single_right]

private theorem div_kernel_sum {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (A : SpaceTime → Space) (z w : SpaceTime) :
    (∑ i : Fin 3, fderiv ℝ κ (z-w) (0,axis i) * A w i) = ⟪A w,spatialGradient κ (z-w)⟫ := by
  simp only [kernel_coord κ hκ,PiLp.inner_apply]
  rfl

/-- The spatial divergence is the integral against the actual spatial gradient of the kernel. -/
theorem divergence_mollify {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    {A : SpaceTime → Space} (hA : LocallyIntegrable A volume) (z : SpaceTime) :
    Integrable (fun w => ⟪A w,spatialGradient κ (z-w)⟫) volume ∧
      divergence (fun x => mollify κ A (z.1,x)) z.2 = ∫ w, ⟪A w,spatialGradient κ (z-w)⟫ := by
  let d (i : Fin 3) := ((0:ℝ),axis i)
  let term (i : Fin 3) (w : SpaceTime) := fderiv ℝ κ (z-w) (d i) * A w i
  have mi (i : Fin 3) : Integrable (fun w => fderiv ℝ κ (z-w) (d i) • A w) volume :=
    mollify_integrable ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hK.fderiv_apply ℝ (d i)) hA z
  have mt (i : Fin 3) : Integrable (term i) volume := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).integrable_comp (mi i)
  have eqn : (fun w => ∑ i : Fin 3, term i w) = (fun w => ⟪A w,spatialGradient κ (z-w)⟫) := by
    funext w
    exact div_kernel_sum hκ A z w
  have hd : HasFDerivAt (fun x : Space => mollify κ A (z.1,x))
      ((fderiv ℝ (mollify κ A) z).comp (ContinuousLinearMap.inr ℝ ℝ Space)) z.2 :=
    ((smooth_mollify hκ hK hA).differentiable (by simp) z).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right z.1 z.2)
  rw [← eqn,integral_finsetSum _ (fun i _ => mt i)]
  refine ⟨integrable_finsetSum _ (fun i _ => mt i),?_⟩
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (fun x => mollify κ A (z.1,x)) z.2 (axis i) i = _
  rw [hd.fderiv]
  change (fderiv ℝ (mollify κ A) z (d i)) i = _
  rw [fderiv_mollify hκ hK hA]
  exact ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).integral_comp_comm (mi i)).symm

/-- A distributional balance becomes a classical balance wherever the translated
test kernel is supported in the original time interval. -/
theorem WeakBalanceOn.mollify {I : Set ℝ} {u b : SpaceTime → ℝ} {A : SpaceTime → Space}
    (h : WeakBalanceOn I u A b) (hu : LocallyIntegrable u volume) (hA : LocallyIntegrable A volume)
    (hb : LocallyIntegrable b volume) {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hK : HasCompactSupport κ) (z : SpaceTime) (hz : tsupport (fun w : SpaceTime => κ (z-w)) ⊆ Prod.fst ⁻¹' I) :
    timePartial (Acoustic.mollify κ u) z = divergence (fun x => Acoustic.mollify κ A (z.1,x)) z.2 +
      Acoustic.mollify κ b z := by
  let φ := fun w : SpaceTime => κ (z-w)
  have hφ : ContDiff ℝ ∞ φ := hκ.comp (contDiff_const.sub contDiff_id)
  have hφK : HasCompactSupport φ := hK.comp_homeomorph (Homeomorph.subLeft z)
  have weak := (h φ hφ hφK hz).2
  let P := fun w : SpaceTime => timePartial κ (z-w) * u w
  let V := fun w : SpaceTime => ⟪A w,spatialGradient κ (z-w)⟫
  let B := fun w : SpaceTime => κ (z-w) * b w
  have mP : Integrable P volume := mollify_integrable (smooth_timePartial hκ).continuous
    (hK.fderiv_apply ℝ (1,0)) hu z
  have mB : Integrable B volume := mollify_integrable hκ.continuous hK hb z
  obtain ⟨mV,div⟩ := divergence_mollify hκ hK hA z
  have heqn : balanceTest u A b φ = fun w => -P w + V w + B w := by
    funext w
    dsimp only [balanceTest,φ,P,V,B,timePartial]
    rw [fderiv_reflect_kernel hκ,spatialGradient_reflect_kernel hκ,inner_neg_right]
    ring
  change Integrable V volume at mV
  have mN : Integrable (fun w => -P w) volume := mP.neg
  have mNV : Integrable (fun w => -P w+V w) volume := mN.add mV
  rw [heqn] at weak
  change (∫ w, (-P w+V w)+B w) = 0 at weak
  rw [integral_add mNV mB,integral_add mN mV,integral_neg] at weak
  rw [timePartial,fderiv_mollify hκ hK hu,div]
  change (∫ w, P w) = (∫ w, V w) + ∫ w, B w
  linarith only [weak]

end ChaplyginBlowup.Acoustic
