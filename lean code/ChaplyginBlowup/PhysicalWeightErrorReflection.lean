import ChaplyginBlowup.PhysicalWeightedNeumann

/-! The actual weight perturbation commutes with the manuscript's
reflection of the scalar and velocity coordinates. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

theorem physicalWeightError_reflect_apply (a : ℝ) {R : ℝ} (hR : 0 < R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (t : ℝ) (x : Space)
    (hc : c (t,-x) = c (t,x)) (hv : v (t,-x) = -v (t,x))
    (p : ℝ) (w : Space) :
    let P := physicalWeightError a R c v (t,-x) (energyPairMap (p,w))
    physicalWeightError a R c v (t,x) (energyPairMap (p,-w)) = energyPairMap (P.fst,-P.snd) := by
  intro P
  have hP := physicalWeightError_apply a R c v (t,-x) (energyPairMap (p,w))
  have hQ := physicalWeightError_apply a R c v (t,x) (energyPairMap (p,-w))
  let g := conjugatingLogGradient a R x
  change P = energyPairMap
    (⟪v (t,-x),conjugatingLogGradient a R (-x)⟫_ℝ*p-
        (c (t,-x))⁻¹*⟪conjugatingLogGradient a R (-x),w⟫_ℝ,
      ⟪v (t,-x),conjugatingLogGradient a R (-x)⟫_ℝ • w-
        (c (t,-x)^3*p) • conjugatingLogGradient a R (-x)) at hP
  change physicalWeightError a R c v (t,x) (energyPairMap (p,-w)) =
    energyPairMap (⟪v (t,x),g⟫_ℝ*p-(c (t,x))⁻¹*⟪g,-w⟫_ℝ,
      ⟪v (t,x),g⟫_ℝ • (-w)-(c (t,x)^3*p) • g) at hQ
  have hg : conjugatingLogGradient a R (-x) = -g := by
    dsimp only [g,conjugatingLogGradient]
    rw [conjugatingWeight_log_gradient a hR (-x),conjugatingWeight_log_gradient a hR x,norm_neg,smul_neg]
  rw [hg,hc,hv] at hP
  simp only [inner_neg_left,inner_neg_right,neg_neg] at hP
  rw [hQ,hP]
  congr 1
  apply Prod.ext
  · change ⟪v (t,x),g⟫_ℝ*p-(c (t,x))⁻¹*⟪g,-w⟫_ℝ =
      ⟪v (t,x),g⟫_ℝ*p-(c (t,x))⁻¹*(-⟪g,w⟫_ℝ)
    rw [inner_neg_right]
  · change ⟪v (t,x),g⟫_ℝ • (-w)-(c (t,x)^3*p) • g =
      -(⟪v (t,x),g⟫_ℝ • w-(c (t,x)^3*p) • (-g))
    simp only [smul_neg]
    abel

end ChaplyginBlowup.Acoustic
