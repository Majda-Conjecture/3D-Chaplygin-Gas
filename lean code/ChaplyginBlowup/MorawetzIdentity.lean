import ChaplyginBlowup.MorawetzBulk
import ChaplyginBlowup.RadialSurfaceFlux
import ChaplyginBlowup.MomentumTime

/-! Integrate the local identity for smooth compactly supported spatial data to obtain the spatial part of the radial momentum identity. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic
open Helmholtz

private theorem weighted_divergence {R : ℝ} (hR : 0 < R) {J : Space → Space}
    (hJ : ContDiff ℝ 1 J) (hK : HasCompactSupport J) :
    Integrable (fun x => radialWeight R x * divergence J x) volume ∧
    Integrable (fun x => ⟪weightGradient R x,J x⟫) volume ∧
    (∫ x, radialWeight R x * divergence J x) = -(∫ x, ⟪weightGradient R x,J x⟫) := by
  let t (i : Fin 3) (x : Space) := J x i
  have ht (i : Fin 3) : ContDiff ℝ 1 (t i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp hJ
  have htK (i : Fin 3) : HasCompactSupport (t i) :=
    hK.comp_left (g := EuclideanSpace.proj i) (map_zero _)
  let A (i : Fin 3) (x : Space) := radialWeight R x * fderiv ℝ (t i) x (axis i)
  let B (i : Fin 3) (x : Space) := ⟪weightGradient R x,axis i⟫ * t i x
  have hA (i : Fin 3) : Integrable (A i) volume :=
    ((radialWeight_lipschitz hR).continuous.mul
      (((ht i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
        ((((htK i).fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] ℝ => L (axis i)) rfl).mul_left)
  have hB (i : Fin 3) : Integrable (B i) volume :=
    component_mul_integrable hR (ht i).continuous (htK i) (axis i)
  have ea (x : Space) : radialWeight R x * divergence J x = ∑ i, A i x := by
    rw [divergence,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = radialWeight R x * fderiv ℝ (fun y => J y i) x (axis i)
    rw [VectorPotential.fderiv_coordinate J x (hJ.differentiable (by simp) x)]
  have eb (x : Space) : ⟪weightGradient R x,J x⟫ = ∑ i, B i x := by
    conv_lhs => rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change J x i * weightGradient R x i = ⟪weightGradient R x,axis i⟫ * J x i
    rw [Newtonian.inner_axis,mul_comm]
  simp_rw [ea,eb]
  refine ⟨integrable_finsetSum _ (fun i _ => hA i),integrable_finsetSum _ (fun i _ => hB i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hA i),integral_finsetSum _ (fun i _ => hB i),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : (∫ x, B i x) = -(∫ x, A i x) := radialWeight_weak_derivative_of_contDiffOne hR (ht i) (htK i) (axis i)
  rw [h,neg_neg]

private theorem momentumCurrent_contDiffOne {c : Space → ℝ} (hc : ContDiff ℝ 1 c) (hc₀ : ∀ x, c x ≠ 0)
    {v : Space → Space} (hv : ContDiff ℝ 1 v) (p ψ : ScalarTest) :
    ContDiff ℝ 1 (momentumCurrent c p ψ v) ∧ HasCompactSupport (momentumCurrent c p ψ v) := by
  have hq : ContDiff ℝ 1 (gradient ψ) := (smooth_gradient ψ.contDiff).of_le (by simp)
  have hp : ContDiff ℝ 1 (p : Space → ℝ) := p.contDiff.of_le (by simp)
  have hψ : ContDiff ℝ 1 (ψ : Space → ℝ) := ψ.contDiff.of_le (by simp)
  have hd : ContDiff ℝ 1 (dilation ψ) := (contDiff_id.inner ℝ hq).add hψ
  have ha := hc.inv hc₀
  have hF : ContDiff ℝ 1 (fun x => vectorFlux (c x) (v x) (gradient ψ x) (p x)) :=
    (ha.smul hq).sub (hp.smul hv)
  have hk : ContDiff ℝ 1 (fun x => (1/2:ℝ)*((c x)^3*(p x)^2 - (c x)⁻¹*‖gradient ψ x‖^2)) :=
    contDiff_const.mul (((hc.pow 3).mul (hp.pow 2)).sub (ha.mul (hq.norm_sq (𝕜 := ℝ))))
  refine ⟨(hd.smul hF).add (hk.smul contDiff_id),?_⟩
  have hK := ψ.hasCompactSupport.union p.hasCompactSupport
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hn
  have h₁ : x ∉ tsupport (ψ : Space → ℝ) := fun h => hn (Or.inl h)
  have h₂ : x ∉ tsupport (p : Space → ℝ) := fun h => hn (Or.inr h)
  have hg : gradient ψ x = 0 := by
    change (InnerProductSpace.toDual ℝ Space).symm (fderiv ℝ (ψ : Space → ℝ) x) = _
    rw [fderiv_of_notMem_tsupport ℝ h₁,map_zero]
  apply hx
  simp [momentumCurrent,dilation,vectorFlux,hg,image_eq_zero_of_notMem_tsupport h₁,
    image_eq_zero_of_notMem_tsupport h₂]

def spatialMomentumResidual (R : ℝ) (c p ψ : Space → ℝ) (v : Space → Space) (x : Space) : ℝ :=
  let q := gradient ψ
  let F := fun y => vectorFlux (c y) (v y) (q y) (p y)
  let s := fun y => scalarFlux (c y) (v y) (q y) (p y)
  radialWeight R x * (divergence F x * dilation ψ x + p x * dilation s x) +
    radialBulk R (c x)⁻¹ ((c x)^3) (p x) x (q x) - morawetzRemainder R c p ψ v x

/-- Spatial Morawetz identity at one time, with both coefficients evaluated on the same fields.
The signed canonical PDE term is the unforced part of the time derivative of the momentum. -/
theorem spatial_morawetz_of_contDiffOne {R : ℝ} (hR : 0 < R) {c : Space → ℝ}
    (hc : ContDiff ℝ 1 c) (hc₀ : ∀ x, c x ≠ 0) {v : Space → Space} (hv : ContDiff ℝ 1 v)
    (p ψ : ScalarTest) :
    Integrable (spatialMomentumResidual R c p ψ v) volume ∧
    (∫ x, spatialMomentumResidual R c p ψ v x) =
      -(1/(2*R^2)) * ∫ x, (c x)⁻¹*(ψ x)^2 ∂surfaceMeasure R := by
  let J := momentumCurrent c p ψ v
  let t (x : Space) := (c x)⁻¹ * (ψ x)^2
  have hψ₁ : ContDiff ℝ 1 (ψ : Space → ℝ) := ψ.contDiff.of_le (by simp)
  have ht₁ : ContDiff ℝ 1 t := (hc.inv hc₀).mul (hψ₁.pow 2)
  have htK : HasCompactSupport t :=
    (ψ.hasCompactSupport.comp_left (g := fun y : ℝ => y^2) (by norm_num)).mul_left
  have hj := momentumCurrent_contDiffOne hc hc₀ hv p ψ
  obtain ⟨hdiv,hjpair,hweak⟩ := weighted_divergence hR hj.1 hj.2
  have ht := radialWeight_flux_integrable_of_contDiffOne hR ht₁ htK
  have htflux := radialWeight_flux_of_contDiffOne hR ht₁ htK
  have he : spatialMomentumResidual R c p ψ v =ᵐ[volume] fun x =>
      (radialWeight R x * divergence J x + ⟪weightGradient R x,J x⟫) -
      (1/2:ℝ)*⟪weightGradient R x,gradient t x⟫ := by
    filter_upwards [ae_off_sphere R] with x hx
    have e := morawetz_current_balance x (hc₀ x) (hc.differentiable (by simp) x)
      (hv.differentiable (by simp) x) (p.contDiff.differentiable (by simp) x) ψ.contDiff
    have h := weighted_current_terms hR hx (p := (p : Space → ℝ)) v (hc.differentiable (by simp) x)
      (hc₀ x) (ψ.contDiff.differentiable (by simp) x)
    dsimp only at e h
    rw [spatialMomentumResidual,e]
    dsimp only [J,t]
    linear_combination h
  refine ⟨((hdiv.add hjpair).sub (ht.const_mul _)).congr he.symm,(integral_congr_ae he).trans ?_⟩
  have d₀ : Integrable (fun x => radialWeight R x * divergence J x) volume := hdiv
  have d₁ : Integrable (fun x => ⟪weightGradient R x,J x⟫) volume := hjpair
  have d₂ : Integrable (fun x => (1/2:ℝ)*⟪weightGradient R x,gradient t x⟫) volume := ht.const_mul _
  have d₃ : Integrable (fun x => radialWeight R x * divergence J x + ⟪weightGradient R x,J x⟫) volume :=
    d₀.add d₁
  change (∫ x, radialWeight R x * divergence J x) = -(∫ x, ⟪weightGradient R x,J x⟫) at hweak
  rw [integral_sub d₃ d₂,integral_add d₀ d₁,
    integral_const_mul,hweak,htflux]
  change _ = -(1/(2*R^2)) * ∫ x, t x ∂surfaceMeasure R
  ring

theorem smooth_spatial_morawetz {R : ℝ} (hR : 0 < R) {c : Space → ℝ}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ x, c x ≠ 0) {v : Space → Space} (hv : ContDiff ℝ ∞ v)
    (p ψ : ScalarTest) :
    Integrable (spatialMomentumResidual R c p ψ v) volume ∧
    (∫ x, spatialMomentumResidual R c p ψ v x) =
      -(1/(2*R^2)) * ∫ x, (c x)⁻¹*(ψ x)^2 ∂surfaceMeasure R :=
  spatial_morawetz_of_contDiffOne hR (hc.of_le (by simp)) hc₀ (hv.of_le (by simp)) p ψ

private theorem dilation_add {f g : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dilation (fun y => f y + g y) x = dilation f x + dilation g x := by
  have eval (u : Space → ℝ) : dilation u x = fderiv ℝ u x x + u x := by
    rw [dilation,real_inner_comm,inner_gradient_left]
  rw [eval,eval,eval,fderiv_fun_add hf hg,add_apply]
  ring

def morawetzVolumeRate (R : ℝ) (c p ψ f G : Space → ℝ) (v : Space → Space) (x : Space) : ℝ :=
  morawetzRemainder R c p ψ v x + radialWeight R x*(G x*dilation ψ x+p x*dilation f x) -
    radialBulk R (c x)⁻¹ ((c x)^3) (p x) x (gradient ψ x)

/-- Actual time derivative of the radial momentum for smooth spatially compact fields and
first-order continuously differentiable background coefficients. The surface flux is exact. -/
theorem morawetz_hasDerivAt_of_contDiffOne_background {R : ℝ} (hR : 0 < R) {p ψ : SpaceTime → ℝ}
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    {K : Set Space} (hK : IsCompact K) (hs : ∀ s, Function.support (fun x => p (s,x)) ⊆ K)
    (t : ℝ) (hS : HasCompactSupport (fun x => ψ (t,x)))
    {c f G : Space → ℝ} {v : Space → Space} (hc : ContDiff ℝ 1 c) (hc₀ : ∀ x, c x ≠ 0)
    (hv : ContDiff ℝ 1 v) (hf : Differentiable ℝ f)
    (hπ : ∀ x, timePartial p (t,x) =
      divergence (fun y => vectorFlux (c y) (v y) (gradient (fun z => ψ (t,z)) y) (p (t,y))) x + G x)
    (hφ : ∀ x, timePartial ψ (t,x) = scalarFlux (c x) (v x) (gradient (fun z => ψ (t,z)) x) (p (t,x)) + f x) :
    let P := fun x => p (t,x)
    let Ψ := fun x => ψ (t,x)
    let V := morawetzVolumeRate R c P Ψ f G v
    Integrable V volume ∧ HasDerivAt (radialMomentum R p ψ)
      ((∫ x, V x) - (1/(2*R^2))*∫ x, (c x)⁻¹*(Ψ x)^2 ∂surfaceMeasure R) t := by
  have hKp : HasCompactSupport (fun x => p (t,x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hs t) hK.isClosed)
  let P : ScalarTest := ⟨fun x => p (t,x),hp.comp (contDiff_const.prodMk contDiff_id),hKp,fun _ _ => trivial⟩
  let Ψ : ScalarTest := ⟨fun x => ψ (t,x),hψ.comp (contDiff_const.prodMk contDiff_id),hS,fun _ _ => trivial⟩
  let b (x : Space) := scalarFlux (c x) (v x) (gradient Ψ x) (P x)
  have hb : Differentiable ℝ b :=
    ((hc.differentiable (by simp) |>.pow 3).mul (P.contDiff.differentiable (by simp))).sub
      ((hv.differentiable (by simp)).inner ℝ ((smooth_gradient Ψ.contDiff).differentiable (by simp)))
  have heq : (fun x => timePartial ψ (t,x)) = fun x => b x + f x := funext hφ
  have H := spatial_morawetz_of_contDiffOne hR hc hc₀ hv P Ψ
  have Ht := radialMomentum_derivative hR hp hψ hK hs t
  let V := morawetzVolumeRate R c P Ψ f G v
  have hP : (P : Space → ℝ) = fun y => p (t,y) := rfl
  have hΨ : (Ψ : Space → ℝ) = fun y => ψ (t,y) := rfl
  have hpoint (x : Space) : momentumRate R p ψ (t,x) - spatialMomentumResidual R c P Ψ v x = V x := by
    rw [momentumRate,spaceDilation_slice (hψ.differentiable (by simp) (t,x)),
      spaceDilation_slice ((smooth_timePartial hψ).differentiable (by simp) (t,x)),
      heq,dilation_add (hb x) (hf x),hπ]
    simp only [V,morawetzVolumeRate,spatialMomentumResidual,b,hP,hΨ]
    ring
  have he : (fun x => momentumRate R p ψ (t,x) - spatialMomentumResidual R c P Ψ v x) =ᵐ[volume] V :=
    .of_forall hpoint
  refine ⟨(Ht.1.sub H.1).congr he,Ht.2.congr_deriv ?_⟩
  have hi : (∫ x, V x) = (∫ x, momentumRate R p ψ (t,x)) - ∫ x, spatialMomentumResidual R c P Ψ v x :=
    (integral_congr_ae he.symm).trans (integral_sub Ht.1 H.1)
  change _ = (∫ x, V x) - (1/(2*R^2))*∫ x, (c x)⁻¹*(Ψ x)^2 ∂surfaceMeasure R
  rw [hi,H.2]
  ring

theorem smooth_morawetz {R : ℝ} (hR : 0 < R) {p ψ : SpaceTime → ℝ}
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    {K : Set Space} (hK : IsCompact K) (hs : ∀ s, Function.support (fun x => p (s,x)) ⊆ K)
    (t : ℝ) (hS : HasCompactSupport (fun x => ψ (t,x)))
    {c f G : Space → ℝ} {v : Space → Space} (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ x, c x ≠ 0)
    (hv : ContDiff ℝ ∞ v) (hf : Differentiable ℝ f)
    (hπ : ∀ x, timePartial p (t,x) =
      divergence (fun y => vectorFlux (c y) (v y) (gradient (fun z => ψ (t,z)) y) (p (t,y))) x + G x)
    (hφ : ∀ x, timePartial ψ (t,x) = scalarFlux (c x) (v x) (gradient (fun z => ψ (t,z)) x) (p (t,x)) + f x) :
    let P := fun x => p (t,x)
    let Ψ := fun x => ψ (t,x)
    let V := morawetzVolumeRate R c P Ψ f G v
    Integrable V volume ∧ HasDerivAt (radialMomentum R p ψ)
      ((∫ x, V x) - (1/(2*R^2))*∫ x, (c x)⁻¹*(Ψ x)^2 ∂surfaceMeasure R) t :=
  morawetz_hasDerivAt_of_contDiffOne_background hR hp hψ hK hs t hS
    (hc.of_le (by simp)) hc₀ (hv.of_le (by simp)) hf hπ hφ

end ChaplyginBlowup.Acoustic
