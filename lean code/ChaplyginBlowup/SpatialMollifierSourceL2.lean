import ChaplyginBlowup.SpatialMollifierSourceColumn
import ChaplyginBlowup.ProjectedSpatialMollifier

/-! The same pure spatial convolution converges in the joint L² norm
of each square-integrable input, with time untouched. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Dyadic

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Read the physical convolution error norm on the same Hilbert L² slice. -/
theorem eLpNorm_spatiallyMollify_sub_of_slice (n : ℕ) (F : SpaceTime → E) (t : ℝ)
    (u : HilbertSpatialL2 E) (hu : (u : Space → E) =ᵐ[volume] fun x => F (t,x)) :
    eLpNorm (fun x => spatiallyMollify n F (t,x)-F (t,x)) 2 volume =
      ‖spatialMollifier n u-u‖ₑ := by
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  have he (x : Space) : spatiallyMollify n F (t,x) =
      spatialConvolution (spatialSmoothingKernel n) u x := by
    change (∫ y, spatialSmoothingKernel n (x-y) • F (t,y)) =
      ∫ y, spatialSmoothingKernel n (x-y) • u y
    exact integral_congr_ae (hu.mono fun y hy => congrArg (spatialSmoothingKernel n (x-y) • ·) hy.symm)
  filter_upwards [hu,spatialMollifier_ae_spatialConvolution n u,Lp.coeFn_sub (spatialMollifier n u) u]
    with x hx hJ hSub
  change (spatialMollifier n u-u) x = spatialMollifier n u x-u x at hSub
  rw [he,hSub,hJ,hx]

/-- Strong approximation of actual inputs by pure spatial convolution in the
joint time-space energy norm. -/
theorem spatiallyMollify_l2_error_zero {τ : Measure ℝ} [SFinite τ] {F : SpaceTime → E}
    (hF : StronglyMeasurable F) (hLp : MemLp F 2 (τ.prod volume)) :
    Tendsto (fun n => eLpNorm (spatiallyMollify n F-F) 2 (τ.prod volume)) atTop (𝓝 0) := by
  let f (n : ℕ) := spatiallyMollify n F-F
  let A (n : ℕ) (t : ℝ) := eLpNorm (fun x => f n (t,x)) 2 volume
  let U (t : ℝ) := eLpNorm (fun x => F (t,x)) 2 volume
  have hM (n : ℕ) : AEStronglyMeasurable (f n) (τ.prod volume) :=
    ((stronglyMeasurable_spatiallyMollify n hF).sub hF).aestronglyMeasurable
  have hA (n : ℕ) : AEMeasurable (A n) τ := aemeasurable_slice_l2 (hM n)
  have hFubini {g : SpaceTime → E} (hg : AEStronglyMeasurable g (τ.prod volume)) :
      (eLpNorm g 2 (τ.prod volume))^2 =
        ∫⁻ t, (eLpNorm (fun x => g (t,x)) 2 volume)^2 ∂τ := by
    simp only [l2_square_integral]
    exact lintegral_prod _ (hg.enorm.pow_const (2:ℕ))
  have hDomInt : (∫⁻ t, (2*U t)^2 ∂τ) ≠ ⊤ := by
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (by norm_num),← hFubini hF.aestronglyMeasurable]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hLp.2.ne)
  have hDom (n : ℕ) : ∀ᵐ t ∂τ, A n t ^ 2 ≤ (2*U t)^2 := by
    filter_upwards [l2Slice_ae hLp] with t ht
    let u := l2Slice (volume : Measure Space) F t
    have hu : U t = ‖u‖ₑ := (eLpNorm_congr_ae ht.symm).trans (Lp.enorm_def u).symm
    change A n t ^ 2 ≤ (2 * U t)^2
    rw [show A n t = ‖spatialMollifier n u-u‖ₑ from eLpNorm_spatiallyMollify_sub_of_slice n F t u ht,hu]
    apply pow_le_pow_left' _ 2
    calc
      _ ≤ ‖spatialMollifier n u‖ₑ+‖u‖ₑ := enorm_sub_le ..
      _ ≤ ‖u‖ₑ+‖u‖ₑ := add_le_add_left (enorm_le_iff_norm_le.mpr (spatialMollifier_norm_apply_le n u)) _
      _ = _ := (two_mul _).symm
  have hPoint : ∀ᵐ t ∂τ, Tendsto (fun n => A n t^2) atTop (𝓝 0) := by
    filter_upwards [l2Slice_ae hLp] with t ht
    let u := l2Slice (volume : Measure Space) F t
    have hv : Tendsto (fun n => spatialMollifier n u-u) atTop (𝓝 (0 : HilbertSpatialL2 E)) := by
      simpa only [sub_self] using (spatialMollifier_tendsto u).sub_const u
    simp_rw [show ∀ n, A n t = ‖spatialMollifier n u-u‖ₑ from fun n =>
      eLpNorm_spatiallyMollify_sub_of_slice n F t u ht]
    have he : Tendsto (fun n => ‖spatialMollifier n u-u‖ₑ) atTop (𝓝 (0:ℝ≥0∞)) := by
      simpa only [enorm_zero] using hv.enorm
    have hSq := ((ENNReal.continuous_rpow_const (y := (2:ℝ))).tendsto (0:ℝ≥0∞)).comp he
    simpa only [enorm_zero,Function.comp_def,ENNReal.rpow_two,zero_pow (by decide : (2:ℕ) ≠ 0)] using hSq
  have hLim : Tendsto (fun n => (eLpNorm (f n) 2 (τ.prod volume))^2) atTop (𝓝 0) := by
    simp_rw [hFubini (hM _)]
    simpa only [lintegral_zero] using
      tendsto_lintegral_of_dominated_convergence' (f := fun _ : ℝ => (0:ℝ≥0∞))
        (fun t => (2*U t)^2) (fun n => (hA n).pow_const _) hDom hDomInt hPoint
  have hRoot (a : ℝ≥0∞) : (a^2)^((2:ℝ)⁻¹) = a := by
    rw [← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have h := ((ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).tendsto (0:ℝ≥0∞)).comp hLim
  simpa only [Function.comp_def,hRoot,ENNReal.zero_rpow_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)] using h

end ChaplyginBlowup.Dyadic
