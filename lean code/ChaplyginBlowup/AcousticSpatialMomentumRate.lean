import ChaplyginBlowup.MorawetzIdentity

/-! The spatial Morawetz calculation uses the actual rates on a single time
slice. It can therefore be integrated along absolutely continuous paths. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Helmholtz

private theorem continuous_spatial_dilation {u : Space → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (dilation u) := by
  have hg : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp (hu.continuous_fderiv (by simp))
  exact (continuous_id.inner hg).add hu.continuous

private theorem compact_spatial_dilation {u : Space → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (dilation u) := by
  apply hu.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have hf : u x = 0 := image_eq_zero_of_notMem_tsupport h
  have hg : gradient u x = 0 := by
    rw [gradient,fderiv_of_notMem_tsupport ℝ h,map_zero]
  exact hx (by simp [dilation,hf,hg])

/-- Exact radial momentum work for the two actual acoustic rates and the
original force terms. The spatial boundary integral keeps its sign. -/
theorem spatial_momentumRate_integral {R : ℝ} (hR : 0 < R) {c f G dp dψ : Space → ℝ}
    {v : Space → Space} (hc : ContDiff ℝ 1 c) (hc₀ : ∀ x, c x ≠ 0) (hv : ContDiff ℝ 1 v)
    (p ψ : ScalarTest) (hDp : Continuous dp) (hDψ : ContDiff ℝ 1 dψ)
    (hf : Differentiable ℝ f)
    (hp : ∀ x, dp x = divergence (fun y => vectorFlux (c y) (v y) (gradient ψ y) (p y)) x + G x)
    (hψ : ∀ x, dψ x = scalarFlux (c x) (v x) (gradient ψ x) (p x) + f x) :
    let W (x : Space) := radialWeight R x*(dp x*dilation ψ x+p x*dilation dψ x)
    let V := morawetzVolumeRate R c p ψ f G v
    Integrable V volume ∧
      (∫ x, W x) = (∫ x, V x) - (1/(2*R^2))*∫ x, (c x)⁻¹*(ψ x)^2 ∂surfaceMeasure R := by
  intro W V
  let Q := spatialMomentumResidual R c p ψ v
  let b (x : Space) := scalarFlux (c x) (v x) (gradient ψ x) (p x)
  have hb : Differentiable ℝ b :=
    ((hc.differentiable (by simp) |>.pow 3).mul (p.contDiff.differentiable (by simp))).sub
      ((hv.differentiable (by simp)).inner ℝ ((smooth_gradient ψ.contDiff).differentiable (by simp)))
  have hRate (x : Space) : dilation dψ x = dilation b x+dilation f x := by
    rw [show dψ = fun y => b y+f y from funext hψ]
    have eval (g : Space → ℝ) : dilation g x = fderiv ℝ g x x+g x := by
      rw [dilation,real_inner_comm,inner_gradient_left]
    rw [eval,eval,eval,fderiv_fun_add (hb x) (hf x),add_apply]
    ring
  have hW : Integrable W volume := by
    have hDilation := continuous_spatial_dilation (ψ.contDiff.of_le (by simp))
    have hDilationRate := continuous_spatial_dilation hDψ
    have hω := (radialWeight_lipschitz hR).continuous
    have h₁ := ((hω.mul hDp).mul hDilation).integrable_of_hasCompactSupport (μ := (volume : Measure Space))
      ((compact_spatial_dilation ψ.hasCompactSupport).mul_left)
    have h₂ := ((hω.mul p.continuous).mul hDilationRate).integrable_of_hasCompactSupport (μ := (volume : Measure Space))
      (p.hasCompactSupport.mul_left.mul_right)
    refine (h₁.add h₂).congr ?_
    exact Eventually.of_forall fun x => by dsimp only [W,Pi.add_apply,Pi.mul_apply]; ring
  obtain ⟨hQ,hSurf⟩ := spatial_morawetz_of_contDiffOne hR hc hc₀ hv p ψ
  have he : (fun x => W x-Q x) = V := by
    funext x
    dsimp only [W,Q,V]
    rw [hp,hRate]
    simp only [spatialMomentumResidual,morawetzVolumeRate,b]
    ring
  rw [← he,integral_sub hW hQ,hSurf]
  exact ⟨hW.sub hQ,by ring⟩

end ChaplyginBlowup.Acoustic
