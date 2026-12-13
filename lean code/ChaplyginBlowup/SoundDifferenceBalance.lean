import ChaplyginBlowup.SoundDifferenceEnergy

/-! The exact local balance for a difference of Chaplygin solutions. -/

noncomputable section

open Set ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup

private theorem directional_soundDifferenceEnergy
    {p : Space → ℝ} {q : Space → Space} {x : Space}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) (e : Space) :
    fderiv ℝ (fun y => soundDifferenceEnergy (p y) (q y)) x e =
      p x * fderiv ℝ p x e + ⟪q x,fderiv ℝ q x e⟫ := by
  unfold soundDifferenceEnergy
  have hP := hp.hasFDerivAt.pow 2
  have hQ := hq.hasFDerivAt.norm_sq
  have h := ((hP.add hQ).const_smul (1/2 : ℝ))
  change HasFDerivAt (fun y => (1/2 : ℝ) * (p y ^ 2 + ‖q y‖ ^ 2)) _ x at h
  rw [show (fun y => (p y ^ 2 + ‖q y‖ ^ 2) / 2) =
      (fun y => (1/2 : ℝ) * (p y ^ 2 + ‖q y‖ ^ 2)) by funext y; ring,h.fderiv]
  simp only [smul_apply,add_apply,comp_apply,innerSL_apply_apply,smul_eq_mul,nsmul_eq_mul,
    Nat.reduceSub,pow_one,Nat.cast_ofNat]
  ring

def soundDifferenceWork (v w : Space → Space) (c p : Space → ℝ) (q : Space → Space)
    (x : Space) : ℝ :=
  soundDifferenceEnergy (p x) (q x) * divergence v x +
    (p x)^2 * divergence w x -
    ⟪q x,fderiv ℝ w x (q x)⟫ -
    p x * fderiv ℝ c x (q x)

set_option maxHeartbeats 1800000 in
theorem soundDifferenceEnergy_balance {v w : ℝ → Space → Space} {c a : ℝ → Space → ℝ}
    {T t : ℝ} (hv : SoundEquations v c T) (hw : SoundEquations w a T)
    (ht : t ∈ Ico 0 T) {x : Space}
    (hcₜ : DifferentiableWithinAt ℝ (fun s => c s x) (Ici 0) t)
    (haₜ : DifferentiableWithinAt ℝ (fun s => a s x) (Ici 0) t)
    (hvₜ : DifferentiableWithinAt ℝ (fun s => v s x) (Ici 0) t)
    (hwₜ : DifferentiableWithinAt ℝ (fun s => w s x) (Ici 0) t)
    (hcₓ : DifferentiableAt ℝ (c t) x) (haₓ : DifferentiableAt ℝ (a t) x)
    (hvₓ : DifferentiableAt ℝ (v t) x) (hwₓ : DifferentiableAt ℝ (w t) x) :
    let p (s : ℝ) (y : Space) := c s y - a s y
    let q (s : ℝ) (y : Space) := v s y - w s y
    HasDerivWithinAt (fun s => soundDifferenceEnergy (p s x) (q s x))
      (soundDifferenceWork (v t) (w t) (c t) (p t) (q t) x -
        divergence (fun y => soundDifferenceFlux (v t y) (c t y) (p t y) (q t y)) x) (Ici 0) t := by
  intro p q
  obtain ⟨hp,hq⟩ := soundDifference_derivatives hv hw ht hcₜ haₜ hvₜ hwₜ hcₓ haₓ hvₓ hwₓ
  have hpₓ : DifferentiableAt ℝ (p t) x := hcₓ.sub haₓ
  have hqₓ : DifferentiableAt ℝ (q t) x := hvₓ.sub hwₓ
  let E (y : Space) := soundDifferenceEnergy (p t y) (q t y)
  let S (y : Space) := c t y * p t y
  have hE : DifferentiableAt ℝ E x := by
    have h₁ := ((hpₓ.hasFDerivAt.pow 2).add hqₓ.hasFDerivAt.norm_sq).const_smul (1/2 : ℝ)
    have h₂ : E = fun y => (1/2 : ℝ) * ((p t y)^2 + ‖q t y‖^2) := by
      funext y
      change ((p t y)^2 + ‖q t y‖^2)/2 = _
      ring
    rw [h₂]
    exact h₁.differentiableAt
  have hS : DifferentiableAt ℝ S x := hcₓ.mul hpₓ
  have hb := ((hp.pow 2).add hq.norm_sq).div_const (2:ℝ)
  apply hb.congr_deriv
  change _ = soundDifferenceWork (v t) (w t) (c t) (p t) (q t) x -
    divergence (fun y => E y • v t y - S y • q t y) x
  have hEV : DifferentiableAt ℝ (fun y => E y • v t y) x := hE.smul hvₓ
  have hSQ : DifferentiableAt ℝ (fun y => S y • q t y) x := hS.smul hqₓ
  rw [divergence_sub_at hEV hSQ,
    divergence_scalar_velocity hE hvₓ,divergence_scalar_velocity hS hqₓ,
    fderiv_fun_mul hcₓ hpₓ,directional_soundDifferenceEnergy hpₓ hqₓ]
  simp only [add_apply,smul_apply,smul_eq_mul,
    soundDifferenceWork,S,E,inner_add_right,inner_sub_right,real_inner_smul_right]
  have hGa : fderiv ℝ (a t) x (q t x) = ⟪q t x,gradient (a t) x⟫ := by
    rw [real_inner_comm (gradient (a t) x) (q t x),inner_gradient_left]
  have hGp : fderiv ℝ (p t) x (q t x) = ⟪q t x,gradient (p t) x⟫ := by
    rw [real_inner_comm (gradient (p t) x) (q t x),inner_gradient_left]
  rw [hGa,hGp]
  ring

end ChaplyginBlowup
