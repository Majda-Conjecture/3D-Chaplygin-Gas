import ChaplyginBlowup.AcousticSmoothNorms
import ChaplyginBlowup.AcousticLocalization
import ChaplyginBlowup.ExteriorCutoff

/-! Cutting off the ordinary and annular sources separately preserves their homogeneous Sobolev representatives. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic

private theorem smooth_spatial_divergence {J : SpaceTime → Space} (hJ : ContDiff ℝ ∞ J) :
    ContDiff ℝ ∞ (fun z : SpaceTime => divergence (fun y => J (z.1,y)) z.2) := by
  have he (z : SpaceTime) : divergence (fun y => J (z.1,y)) z.2 =
      ∑ i : Fin 3, fderiv ℝ J z (0,axis i) i := by
    rcases z with ⟨t,x⟩
    have hd : HasFDerivAt (fun y => J (t,y)) ((fderiv ℝ J (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
      (hJ.differentiable (by simp) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
    simp only [divergence,hd.fderiv]
    rfl
  simp_rw [he]
  apply ContDiff.sum
  intro i _
  exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp ((hJ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem smooth_cutPotentialSource {χ : Space → ℝ} {ψ f : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (cutPotentialSource χ ψ f v) :=
  ((hχ.comp contDiff_snd).mul hf).add (hψ.mul (hv.inner ℝ ((smooth_gradient hχ).comp contDiff_snd)))

theorem measurable_cutPressureSource {χ : Space → ℝ} {c p ψ G : SpaceTime → ℝ} {v : SpaceTime → Space}
    (τ : Measure ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0)
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v)
    (mG : AEStronglyMeasurable G (τ.prod volume)) : AEStronglyMeasurable (cutPressureSource χ c p ψ G v) (τ.prod volume) := by
  let A (z : SpaceTime) := vectorFlux (c z) (v z) (spatialGradient ψ z) (p z)
  let J (z : SpaceTime) := ((c z)⁻¹ * ψ z) • gradient χ z.2
  have hA : ContDiff ℝ ∞ A := ((hc.inv hc₀).smul (smooth_spatialGradient hψ)).sub (hp.smul hv)
  have hJ : ContDiff ℝ ∞ J := ((hc.inv hc₀).mul hψ).smul ((smooth_gradient hχ).comp contDiff_snd)
  have hg : ContDiff ℝ ∞ (fun z : SpaceTime => gradient χ z.2) := (smooth_gradient hχ).comp contDiff_snd
  exact ((((hχ.comp contDiff_snd).continuous.aestronglyMeasurable.mul mG).sub (hg.inner ℝ hA).continuous.aestronglyMeasurable).sub
    (smooth_spatial_divergence hJ).continuous.aestronglyMeasurable)

theorem cut_sobolev_sources {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space}
    (τ : Measure ℝ) (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hp : ContDiff ℝ ∞ p)
    (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (mG : AEStronglyMeasurable G (τ.prod volume)) (mH : AEStronglyMeasurable H (τ.prod volume))
    {R : ℝ} (hR : 0 < R) :
    let χ := outerCutoff R
    (Variables.ofFields (cutPressureSource χ c p ψ G v) (cutPotentialSource χ ψ f v)).Sobolev τ ∧
      (Variables.ofFields (cutField χ H) (cutField χ g)).Sobolev τ := by
  let χ := outerCutoff R
  have hχ := outerCutoff_smooth R
  refine ⟨Variables.sobolev_ofFields τ (measurable_cutPressureSource τ hχ hc hc₀ hp hψ hv mG)
    (smooth_cutPotentialSource hχ hψ hf hv) ?_, Variables.sobolev_ofFields τ
    ((hχ.comp contDiff_snd).continuous.aestronglyMeasurable.mul mH) ((hχ.comp contDiff_snd).mul hg) ?_⟩
  · apply Filter.Eventually.of_forall
    intro t
    apply (isCompact_closedBall (0:Space) (2*R)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_of_not_gt
    intro hout
    exact hx (by simp [cutPotentialSource,outerCutoff_outer hR hout.le,(outerCutoff_flat hR x (Or.inr hout)).1])
  · exact Filter.Eventually.of_forall (fun _ => (outerCutoff_compact hR).mul_right)

end ChaplyginBlowup.Acoustic
