import ChaplyginBlowup.AcousticSpatialConvolutionFlux
import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.WeakGradientProduct
import ChaplyginBlowup.AcousticSources

/-! The same pure spatial convolution commutes with the physical weak
gradient of the localized Sobolev potential. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff Convolution RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz Newtonian

/-- Spatial convolution of a cutoff of a canonical potential has the
original cutoff product gradient on every spatial point. -/
theorem gradient_spatialConvolution_cutoff_canonical (κ : ScalarTest)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (g : gradientSpace (volume : Measure Space)) :
    gradient (spatialConvolution κ (fun y => χ y*Helmholtz.potentialOf g y)) =
      spatialConvolution κ (fun y => χ y • g.val y+Helmholtz.potentialOf g y • gradient χ y) := by
  let u := Helmholtz.potentialOf g
  let F (y : Space) := χ y • g.val y+u y • gradient χ y
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hf := hu.continuous_mul hχ.continuous
  have hF : LocallyIntegrable F volume :=
    (((Lp.memLp g.val).locallyIntegrable (by norm_num)).continuous_smul hχ.continuous).add
      (hu.smul_continuous (smooth_gradient hχ).continuous)
  funext x
  apply ext_inner_right ℝ
  intro e
  have hκ : Integrable (fun y => κ (x-y) • F y) volume :=
    κ.hasCompactSupport.convolutionExists_right (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space).flip hF κ.continuous x
  let L := innerSL ℝ e
  have hInner : ⟪spatialConvolution κ F x,e⟫ = ∫ y, ⟪F y,e⟫*κ (x-y) := by
    rw [real_inner_comm]
    change L (∫ y, κ (x-y) • F y) = _
    rw [← L.integral_comp_comm hκ]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change ⟪e,κ (x-y) • F y⟫ = _
      rw [real_inner_smul_right,real_inner_comm,mul_comm]
  change ⟪gradient (spatialConvolution κ (fun y => χ y*u y)) x,e⟫ = ⟪spatialConvolution κ F x,e⟫
  rw [inner_gradient_left,spatialConvolution_fderiv_of_locallyIntegrable κ hf,hInner]
  have hFlip (y : Space) : fderiv ℝ (reflected κ x : Space → ℝ) y e =
      -(fderiv ℝ (κ : Space → ℝ) (x-y) e) := by
    rw [← inner_gradient_left,reflected_gradient,inner_neg_left,inner_gradient_left]
  have h := weak_gradient_product (potentialOf_mem g) hχ (reflected κ x) e
  simp only [hFlip,reflected_apply,mul_neg,integral_neg,neg_inj] at h
  simpa only [smul_eq_mul,mul_comm] using h

/-- After cutting off the original weak solution, the true gradient of its
mollified potential equals the pure spatial convolution of the physical
localized gradient, at every spatial point on almost every original time. -/
theorem Variables.Sobolev.gradient_spatialConvolution_cutoff {τ : Measure ℝ}
    {U : Variables ℝ} (hU : U.Sobolev τ) (κ : ScalarTest)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∀ᵐ t ∂τ,
      gradient (spatialConvolution κ (fun y => cutField χ U.potential (t,y))) =
        spatialConvolution κ (fun y => localizedGradient χ U.potential U.q (t,y)) := by
  filter_upwards [hU.slices] with t ht
  obtain ⟨g,hq,hψ⟩ := ht
  have hL : spatialConvolution κ (fun y => cutField χ U.potential (t,y)) =
      spatialConvolution κ (fun y => χ y*Helmholtz.potentialOf g y) := by
    funext x
    apply integral_congr_ae
    filter_upwards [hψ] with y hy
    rw [cutField,hy]
  have hR : spatialConvolution κ (fun y => localizedGradient χ U.potential U.q (t,y)) =
      spatialConvolution κ (fun y => χ y • g.val y+Helmholtz.potentialOf g y • gradient χ y) := by
    funext x
    apply integral_congr_ae
    filter_upwards [hq,hψ] with y hqy hψy
    rw [localizedGradient,hqy,hψy]
  rw [hL,hR,gradient_spatialConvolution_cutoff_canonical κ hχ g]

end ChaplyginBlowup.Acoustic
