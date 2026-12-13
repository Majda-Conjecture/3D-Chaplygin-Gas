import ChaplyginBlowup.AcousticEnergy
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! Derive the local divergence identity for radial momentum from the acoustic equations and the symmetry of the second spatial derivatives. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic

def dilation (ψ : Space → ℝ) (x : Space) : ℝ := ⟪x,gradient ψ x⟫ + ψ x

def momentumCurrent (c p ψ : Space → ℝ) (v : Space → Space) (x : Space) : Space :=
  dilation ψ x • vectorFlux (c x) (v x) (gradient ψ x) (p x) +
    ((1/2:ℝ) * ((c x)^3*(p x)^2 - (c x)⁻¹ * ‖gradient ψ x‖^2)) • x

theorem smooth_gradient {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (gradient ψ) :=
  (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (hψ.fderiv_right (m := ∞) (by simp))

private theorem hessian_inner_swap {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x u w : Space) :
    ⟪u,fderiv ℝ (gradient ψ) x w⟫ = ⟪w,fderiv ℝ (gradient ψ) x u⟫ := by
  let L := (InnerProductSpace.toDual ℝ Space).symm
  have hd := (hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hgrad : fderiv ℝ (gradient ψ) x = L.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ ψ) x) :=
    (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have pair (s t : Space) : ⟪s, fderiv ℝ (gradient ψ) x t⟫ = fderiv ℝ (fderiv ℝ ψ) x t s := by
    rw [hgrad,ContinuousLinearMap.comp_apply,real_inner_comm]
    change ((InnerProductSpace.toDual ℝ Space) (L _) : Space →L[ℝ] ℝ) s = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [pair,pair]
  have hfinite (n : ℕ) : ContDiff ℝ n ψ := hψ.of_le (mod_cast le_top)
  have h₂ : ContDiff ℝ 2 ψ := hfinite 2
  exact (h₂.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem dilation_derivative {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ) (x z : Space) :
    fderiv ℝ (dilation ψ) x z = ⟪z,fderiv ℝ (gradient ψ) x x⟫ + 2*⟪gradient ψ x,z⟫ := by
  have hq := (smooth_gradient hψ).differentiable (by simp) x
  unfold dilation
  have hi : DifferentiableAt ℝ (fun y : Space => y) x := differentiableAt_fun_id
  rw [fderiv_fun_add (hi.inner ℝ hq) (hψ.differentiable (by simp) x),
    add_apply,fderiv_inner_apply (𝕜 := ℝ) hi hq,
    hessian_inner_swap hψ x x z,← inner_gradient_left]
  simp only [fderiv_fun_id,ContinuousLinearMap.id_apply]
  rw [real_inner_comm z (gradient ψ x)]
  ring

private theorem divergence_add {F J : Space → Space} {x : Space}
    (hF : DifferentiableAt ℝ F x) (hJ : DifferentiableAt ℝ J x) :
    divergence (fun y => F y + J y) x = divergence F x + divergence J x := by
  simp only [divergence,fderiv_fun_add hF hJ,add_apply,PiLp.add_apply,Finset.sum_add_distrib]

private theorem divergence_identity (x : Space) : divergence (fun y : Space => y) x = 3 := by
  simp [divergence,axis]

/-- The unweighted spatial identity. Multiplication by Θ and integration by parts yields
the weighted terms and the spherical measure in the paper. -/
theorem morawetz_current_balance {c p ψ : Space → ℝ} {v : Space → Space} (x : Space)
    (hc₀ : c x ≠ 0) (hc : DifferentiableAt ℝ c x) (hv : DifferentiableAt ℝ v x)
    (hp : DifferentiableAt ℝ p x) (hψ : ContDiff ℝ ∞ ψ) :
    let q := gradient ψ
    let F := fun y => vectorFlux (c y) (v y) (q y) (p y)
    let s := fun y => scalarFlux (c y) (v y) (q y) (p y)
    divergence F x * dilation ψ x + p x * dilation s x =
      divergence (momentumCurrent c p ψ v) x - (1/2:ℝ)*((c x)⁻¹*‖q x‖^2+(c x)^3*(p x)^2)
      + (1/2:ℝ)*(fderiv ℝ (fun y => (c y)^3) x x*(p x)^2+
        fderiv ℝ (fun y => (c y)⁻¹) x x*‖q x‖^2)
      + p x*⟪v x-fderiv ℝ v x x,q x⟫ := by
  let q := gradient ψ
  let a := fun y => (c y)⁻¹
  let b := fun y => (c y)^3
  let F := fun y => vectorFlux (c y) (v y) (q y) (p y)
  let s := fun y => scalarFlux (c y) (v y) (q y) (p y)
  let k := fun y => (1/2:ℝ)*(b y*(p y)^2 - a y*‖q y‖^2)
  have hq : DifferentiableAt ℝ q x := (smooth_gradient hψ).differentiable (by simp) x
  have ha : DifferentiableAt ℝ a x := hc.inv hc₀
  have hb : DifferentiableAt ℝ b x := hc.pow 3
  have hF : DifferentiableAt ℝ F x := (ha.smul hq).sub (hp.smul hv)
  have hD : DifferentiableAt ℝ (dilation ψ) x :=
    (differentiableAt_id.inner ℝ hq).add (hψ.differentiable (by simp) x)
  have hnorm := hq.hasFDerivAt.norm_sq
  have hk₀ := ((hb.hasFDerivAt.mul (hp.hasFDerivAt.pow 2)).sub
    (ha.hasFDerivAt.mul hnorm)).const_mul (1/2:ℝ)
  change HasFDerivAt k _ x at hk₀
  have hk : DifferentiableAt ℝ k x := hk₀.differentiableAt
  have hdK : fderiv ℝ k x x = (1/2:ℝ)*(fderiv ℝ b x x*(p x)^2 +
      2*b x*p x*fderiv ℝ p x x - fderiv ℝ a x x*‖q x‖^2 - 2*a x*⟪q x,fderiv ℝ q x x⟫) := by
    rw [hk₀.fderiv]
    simp [ContinuousLinearMap.comp_apply,innerSL_apply_apply]
    ring
  have hdS : fderiv ℝ s x x = b x*fderiv ℝ p x x+p x*fderiv ℝ b x x-
      (⟪v x,fderiv ℝ q x x⟫ + ⟪fderiv ℝ v x x,q x⟫) := by
    change fderiv ℝ (fun y => b y*p y - ⟪v y,q y⟫) x x = _
    have hbp : DifferentiableAt ℝ (fun y => b y*p y) x := hb.mul hp
    rw [fderiv_fun_sub hbp (hv.inner ℝ hq),sub_apply,
      fderiv_fun_mul hb hp,fderiv_inner_apply (𝕜 := ℝ) hv hq]
    rfl
  have hdiv : divergence (momentumCurrent c p ψ v) x =
      dilation ψ x * divergence F x + fderiv ℝ (dilation ψ) x (F x) +
      (k x * 3 + fderiv ℝ k x x) := by
    change divergence (fun y => dilation ψ y • F y + k y • y) x = _
    have h₁ : DifferentiableAt ℝ (fun y => dilation ψ y • F y) x := hD.smul hF
    have hi : DifferentiableAt ℝ (fun y : Space => y) x := differentiableAt_fun_id
    have h₂ : DifferentiableAt ℝ (fun y => k y • y) x := hk.smul hi
    rw [divergence_add h₁ h₂,divergence_scalar_velocity hD hF,divergence_scalar_velocity hk hi,divergence_identity]
  change divergence F x * dilation ψ x + p x * dilation s x = _
  rw [hdiv,hdK,dilation_derivative hψ x (F x)]
  have hsx : dilation s x = fderiv ℝ s x x + s x := by
    rw [dilation,real_inner_comm,inner_gradient_left]
  rw [hsx,hdS]
  change _ = _ - (1/2:ℝ)*(a x*‖q x‖^2+b x*(p x)^2) +
    (1/2:ℝ)*(fderiv ℝ b x x*(p x)^2+fderiv ℝ a x x*‖q x‖^2) +
    p x*⟪v x-fderiv ℝ v x x,q x⟫
  simp only [F,s,vectorFlux,scalarFlux,k,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right]
  dsimp only [a,b,q]
  simp only [real_inner_self_eq_norm_sq]
  rw [real_inner_comm (gradient ψ x) (v x)]
  ring

end ChaplyginBlowup.Acoustic
