import ChaplyginBlowup.CutoffForcingLimit
import ChaplyginBlowup.SobolevCutoffLimit
import ChaplyginBlowup.AcousticEnergyIncrement

/-! Include the additional terms from the spatial cutoff in the ordinary part of the source. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

theorem cut_mixed_equations {I : Set ℝ} {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p)
    (hψ : ContDiff ℝ ∞ ψ)
    (hP : ∀ t ∈ I, ∀ x, timePartial p (t,x) =
      divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + (G+H) (t,x))
    (hΨ : ∀ t ∈ I, ∀ x, timePartial ψ (t,x) =
      scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + (f+g) (t,x))
    {R : ℝ} (hR : 0 < R) :
    let χ := outerCutoff R
    CompactAcousticOn I c (cutField χ p) (cutField χ ψ) (cutPotentialSource χ ψ f v + cutField χ g)
      (cutPressureSource χ c p ψ G v + cutField χ H) v := by
  let χ := outerCutoff R
  have h := compactAcousticOn_cut hc hc₀ hv hp hψ hP hΨ (outerCutoff_smooth R) (outerCutoff_compact hR)
  have hf : cutPotentialSource χ ψ (f+g) v = cutPotentialSource χ ψ f v + cutField χ g := by
    funext z
    simp only [cutPotentialSource,cutField,Pi.add_apply]
    ring
  have hG : cutPressureSource χ c p ψ (G+H) v = cutPressureSource χ c p ψ G v + cutField χ H := by
    funext z
    simp only [cutPressureSource,cutField,Pi.add_apply]
    ring
  change CompactAcousticOn I c (cutField χ p) (cutField χ ψ) (cutPotentialSource χ ψ f v + cutField χ g)
    (cutPressureSource χ c p ψ G v + cutField χ H) v
  rw [← hf,← hG]
  exact h

theorem ofFields_cut (R : ℝ) (p u : SpaceTime → ℝ) (t : ℝ) (x : Space)
    (hu : DifferentiableAt ℝ (fun y => u (t,y)) x) :
    (Variables.ofFields (cutField (outerCutoff R) p) (cutField (outerCutoff R) u)).p (t,x) =
      ((Variables.ofFields p u).spatialCut R).p (t,x) ∧
    (Variables.ofFields (cutField (outerCutoff R) p) (cutField (outerCutoff R) u)).q (t,x) =
      ((Variables.ofFields p u).spatialCut R).q (t,x) ∧
    (Variables.ofFields (cutField (outerCutoff R) p) (cutField (outerCutoff R) u)).potential (t,x) =
      ((Variables.ofFields p u).spatialCut R).potential (t,x) :=
  ⟨rfl,gradient_product ((outerCutoff_smooth R).differentiable (by simp) x) hu,rfl⟩

theorem ordinary_cut_difference {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v)
    (R t : ℝ) (hf : Differentiable ℝ (fun x => f (t,x))) (x : Space) :
    let χ := outerCutoff R
    let V := Variables.ofFields G f
    let W := Variables.ofFields (cutPressureSource χ c p ψ G v) (cutPotentialSource χ ψ f v)
    |W.p (t,x)-V.p (t,x)| + ‖W.q (t,x)-V.q (t,x)‖ ≤ V.cutError R (t,x) + cutForcingOn R c p ψ v (t,x) := by
  let χ := outerCutoff R
  let V := Variables.ofFields G f
  let W := Variables.ofFields (cutPressureSource χ c p ψ G v) (cutPotentialSource χ ψ f v)
  let S := V.spatialCut R
  let e := pressureCutError χ (fun y => (c (t,y))⁻¹) (p (t,x)) (ψ (t,x)) (v (t,x)) (gradient (fun y => ψ (t,y)) x) x
  let b (y : Space) := ψ (t,y)*⟪v (t,y),gradient χ y⟫
  have hχ := outerCutoff_smooth R
  have hs : ContDiff ℝ ∞ (fun y : Space => (t,y)) := contDiff_const.prodMk contDiff_id
  have hb : Differentiable ℝ b := (((hψ.comp hs).mul ((hv.comp hs).inner ℝ (smooth_gradient hχ))).differentiable (by simp))
  have ep : W.p (t,x) - S.p (t,x) = e := by
    have h := pressureCutError_eq (p := p) (G := G) (v := v) hc hc₀ hψ hχ t x
    rw [spatialGradient_slice (hψ.differentiable (by simp) _)] at h
    exact h
  have eqn : W.q (t,x) = S.q (t,x) + gradient b x := by
    change gradient (fun y => (χ y * f (t,y)) + b y) x = _
    rw [gradient_sum (f := fun y => χ y*f (t,y)) ((hχ.differentiable (by simp)).mul hf) hb,
      gradient_product (hχ.differentiable (by simp) x) (hf x)]
    rfl
  have hp' : |W.p (t,x)-V.p (t,x)| ≤ |S.p (t,x)-V.p (t,x)| + |e| := by
    have h : W.p (t,x)-V.p (t,x) = (S.p (t,x)-V.p (t,x))+e := by linarith only [ep]
    rw [h]; exact abs_add_le _ _
  have hq' : ‖W.q (t,x)-V.q (t,x)‖ ≤ ‖S.q (t,x)-V.q (t,x)‖ + ‖gradient b x‖ := by
    rw [eqn,show S.q (t,x)+gradient b x-V.q (t,x) = (S.q (t,x)-V.q (t,x))+gradient b x by abel]
    exact norm_add_le _ _
  change |W.p (t,x)-V.p (t,x)| + ‖W.q (t,x)-V.q (t,x)‖ ≤
    (|S.p (t,x)-V.p (t,x)|+‖S.q (t,x)-V.q (t,x)‖)+(|e|+‖gradient b x‖)
  linarith only [hp',hq']

end ChaplyginBlowup.Acoustic
