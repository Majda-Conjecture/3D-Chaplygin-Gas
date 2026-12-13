import ChaplyginBlowup.AcousticTimeSlab

/-! Multiply the acoustic solution by a spatial cutoff and compute all additional source terms in both equations. -/
noncomputable section
open Set
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

def cutField (χ : Space → ℝ) (u : SpaceTime → ℝ) (z : SpaceTime) : ℝ := χ z.2 * u z

def cutPotentialSource (χ : Space → ℝ) (ψ f : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) : ℝ := χ z.2 * f z + ψ z * ⟪v z, gradient χ z.2⟫

def cutPressureSource (χ : Space → ℝ) (c p ψ G : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) : ℝ :=
  χ z.2 * G z - ⟪gradient χ z.2, vectorFlux (c z) (v z) (spatialGradient ψ z) (p z)⟫ -
    divergence (fun y => ((c (z.1,y))⁻¹ * ψ (z.1,y)) • gradient χ y) z.2

theorem gradient_product {χ u : Space → ℝ} {x : Space}
    (hχ : DifferentiableAt ℝ χ x) (hu : DifferentiableAt ℝ u x) :
    gradient (fun y => χ y * u y) x = χ x • gradient u x + u x • gradient χ x := by
  simp only [gradient, fderiv_fun_mul hχ hu, map_add, map_smul]

theorem spatialGradient_cut {χ : Space → ℝ} {u : SpaceTime → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Space) :
    spatialGradient (cutField χ u) (t,x) = χ x • spatialGradient u (t,x) + u (t,x) • gradient χ x := by
  have hU : ContDiff ℝ ∞ (cutField χ u) := (hχ.comp contDiff_snd).mul hu
  rw [spatialGradient_slice (hU.differentiable (by simp) _), spatialGradient_slice (hu.differentiable (by simp) _)]
  exact gradient_product (hχ.differentiable (by simp) x)
    ((hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x)

theorem timePartial_cut {χ : Space → ℝ} {u : SpaceTime → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Space) :
    timePartial (cutField χ u) (t,x) = χ x * timePartial u (t,x) := by
  have hU : ContDiff ℝ ∞ (cutField χ u) := (hχ.comp contDiff_snd).mul hu
  exact (slice_derivative (hU.differentiable (by simp) (t,x))).unique
    ((slice_derivative (hu.differentiable (by simp) (t,x))).const_mul (χ x))

/-- The original smooth solution can have unbounded spatial support. The
localized pair solves both equations on exactly the original time interval. -/
theorem compactAcousticOn_cut {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    (hP : ∀ t ∈ I, ∀ x, timePartial p (t,x) =
      divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + G (t,x))
    (hΨ : ∀ t ∈ I, ∀ x, timePartial ψ (t,x) =
      scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + f (t,x))
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    CompactAcousticOn I c (cutField χ p) (cutField χ ψ) (cutPotentialSource χ ψ f v)
      (cutPressureSource χ c p ψ G v) v := by
  refine ⟨hc,hc₀,hv,(hχ.comp contDiff_snd).mul hp,(hχ.comp contDiff_snd).mul hψ,
    ⟨tsupport χ,hs,fun t => union_subset tsupport_mul_subset_left tsupport_mul_subset_left⟩,?_,?_⟩
  · intro t ht x
    let F (y : Space) := vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))
    let J (y : Space) := ((c (t,y))⁻¹ * ψ (t,y)) • gradient χ y
    have hsli : ContDiff ℝ ∞ (fun y : Space => (t,y)) := contDiff_const.prodMk contDiff_id
    have hF : ContDiff ℝ ∞ F := ((((hc.inv hc₀).comp hsli).smul ((smooth_spatialGradient hψ).comp hsli)).sub
      ((hp.comp hsli).smul (hv.comp hsli)))
    have hJ : ContDiff ℝ ∞ J := ((((hc.inv hc₀).comp hsli).mul (hψ.comp hsli)).smul (smooth_gradient hχ))
    have eF : (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient (cutField χ ψ) (t,y)) (cutField χ p (t,y))) =
        fun y => χ y • F y + J y := by
      funext y
      rw [spatialGradient_cut hχ hψ]
      simp only [F,J,vectorFlux,cutField,smul_add,smul_sub,smul_smul]
      module
    have hD : divergence (fun y => χ y • F y + J y) x =
        divergence (fun y => χ y • F y) x + divergence J x := by
      have hB : DifferentiableAt ℝ (fun y => χ y • F y) x := (hχ.smul hF).differentiable (by simp) x
      simp only [divergence,fderiv_fun_add hB
        (hJ.differentiable (by simp) x),add_apply,PiLp.add_apply,Finset.sum_add_distrib]
    rw [timePartial_cut hχ hp,hP t ht x,eF,hD,divergence_scalar_velocity
      (hχ.differentiable (by simp) x) (hF.differentiable (by simp) x)]
    change χ x * (divergence F x + G (t,x)) = _ + (χ x * G (t,x) - ⟪gradient χ x,F x⟫ - divergence J x)
    rw [inner_gradient_left]
    ring
  · intro t ht x
    rw [timePartial_cut hχ hψ,hΨ t ht x,spatialGradient_cut hχ hψ]
    simp only [cutField,cutPotentialSource,scalarFlux,inner_add_right,real_inner_smul_right]
    ring

/-- Expanded pressure error. This formula uses only the first spatial
derivatives of the unknowns and at most two derivatives of the cutoff. -/
theorem cutPressureSource_expanded {c p ψ G : SpaceTime → ℝ} {v : SpaceTime → Space}
    {χ : Space → ℝ} (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ) (t : ℝ) (x : Space) :
    cutPressureSource χ c p ψ G v (t,x) - χ x * G (t,x) =
      p (t,x) * ⟪gradient χ x,v (t,x)⟫ -
      2 * (c (t,x))⁻¹ * ⟪gradient χ x,spatialGradient ψ (t,x)⟫ -
      ψ (t,x) * (fderiv ℝ (fun y => (c (t,y))⁻¹) x (gradient χ x) +
        (c (t,x))⁻¹ * divergence (gradient χ) x) := by
  have hs : ContDiff ℝ ∞ (fun y : Space => (t,y)) := contDiff_const.prodMk contDiff_id
  have ha : DifferentiableAt ℝ (fun y => (c (t,y))⁻¹) x := ((hc.inv hc₀).comp hs).differentiable (by simp) x
  have hu : DifferentiableAt ℝ (fun y => ψ (t,y)) x := (hψ.comp hs).differentiable (by simp) x
  have hprod : DifferentiableAt ℝ (fun y => (c (t,y))⁻¹ * ψ (t,y)) x := ha.mul hu
  dsimp only [cutPressureSource]
  rw [divergence_scalar_velocity hprod ((smooth_gradient hχ).differentiable (by simp) x),
    fderiv_fun_mul ha hu,spatialGradient_slice (hψ.differentiable (by simp) _)]
  simp only [vectorFlux,inner_sub_right,real_inner_smul_right,add_apply,smul_apply,smul_eq_mul]
  have pair : ⟪gradient χ x,gradient (fun y => ψ (t,y)) x⟫ =
      fderiv ℝ (fun y => ψ (t,y)) x (gradient χ x) :=
    (real_inner_comm _ _).trans inner_gradient_left
  rw [pair]
  ring

end ChaplyginBlowup.Acoustic
