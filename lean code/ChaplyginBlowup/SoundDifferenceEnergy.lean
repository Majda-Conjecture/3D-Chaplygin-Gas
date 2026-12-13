import ChaplyginBlowup.AcousticEnergy

/-! Local energy for a difference of two actual Chaplygin sound-speed solutions. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff

namespace ChaplyginBlowup

def soundDifferenceEnergy (p : ℝ) (q : Space) : ℝ := (p ^ 2 + ‖q‖ ^ 2) / 2

def soundDifferenceFlux (v : Space) (c p : ℝ) (q : Space) : Space :=
  soundDifferenceEnergy p q • v - (c * p) • q

theorem soundDifferenceEnergy_nonneg (p : ℝ) (q : Space) :
    0 ≤ soundDifferenceEnergy p q := by
  unfold soundDifferenceEnergy
  positivity

theorem abs_mul_norm_le_soundDifferenceEnergy (p : ℝ) (q : Space) :
    |p| * ‖q‖ ≤ soundDifferenceEnergy p q := by
  unfold soundDifferenceEnergy
  have h := sq_nonneg (|p| - ‖q‖)
  rw [sub_sq,sq_abs] at h
  linarith

theorem soundDifferenceEnergy_eq_zero {p : ℝ} {q : Space}
    (h : soundDifferenceEnergy p q = 0) : p = 0 ∧ q = 0 := by
  unfold soundDifferenceEnergy at h
  have hp : p ^ 2 = 0 := by nlinarith [sq_nonneg p,sq_nonneg ‖q‖]
  have hq : ‖q‖ ^ 2 = 0 := by nlinarith [sq_nonneg p,sq_nonneg ‖q‖]
  exact ⟨mul_self_eq_zero.mp (by simpa only [pow_two] using hp),
    norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hq))⟩

theorem norm_soundDifferenceFlux_le (v : Space) (c p : ℝ) (q : Space) :
    ‖soundDifferenceFlux v c p q‖ ≤ (‖v‖ + |c|) * soundDifferenceEnergy p q := by
  let E := soundDifferenceEnergy p q
  have hE : 0 ≤ E := soundDifferenceEnergy_nonneg p q
  have hProd : |p| * ‖q‖ ≤ E := abs_mul_norm_le_soundDifferenceEnergy p q
  calc
    _ ≤ ‖E • v‖ + ‖(c * p) • q‖ := norm_sub_le .. 
    _ = ‖v‖ * E + |c| * (|p| * ‖q‖) := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hE,Real.norm_eq_abs,abs_mul]
      ring
    _ ≤ (‖v‖ + |c|) * E := by
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hProd (abs_nonneg _))

theorem divergence_sub_at {a b : Space → Space} {x : Space}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    divergence (fun y => a y - b y) x = divergence a x - divergence b x := by
  simp only [divergence,fderiv_fun_sub ha hb,sub_apply,PiLp.sub_apply,
    Finset.sum_sub_distrib]

set_option maxHeartbeats 1600000 in
/-- Subtracting the two sound-speed equations uses the reference solution as
the principal coefficient. Coefficients of the other solution are lower order. -/
theorem soundDifference_derivatives {v w : ℝ → Space → Space} {c a : ℝ → Space → ℝ}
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
    HasDerivWithinAt (fun s => p s x)
      (c t x * divergence (q t) x + p t x * divergence (w t) x -
        fderiv ℝ (a t) x (q t x) - fderiv ℝ (p t) x (v t x)) (Ici 0) t ∧
    HasDerivWithinAt (fun s => q s x)
      (c t x • gradient (p t) x + p t x • gradient (a t) x -
        fderiv ℝ (w t) x (q t x) - fderiv ℝ (q t) x (v t x)) (Ici 0) t := by
  intro p q
  have h₀ := hv t ht x
  have h₁ := hw t ht x
  have hdiv : divergence (q t) x = divergence (v t) x - divergence (w t) x :=
    divergence_sub_at hvₓ hwₓ
  have hgrad : gradient (p t) x = gradient (c t) x - gradient (a t) x := by
    simp only [p,gradient,fderiv_fun_sub hcₓ haₓ,map_sub]
  have hdp : HasDerivWithinAt (fun s => p s x)
      (derivWithin (fun s => c s x) (Ici 0) t - derivWithin (fun s => a s x) (Ici 0) t) (Ici 0) t :=
    hcₜ.hasDerivWithinAt.sub haₜ.hasDerivWithinAt
  have hdq : HasDerivWithinAt (fun s => q s x)
      (derivWithin (fun s => v s x) (Ici 0) t - derivWithin (fun s => w s x) (Ici 0) t) (Ici 0) t :=
    hvₜ.hasDerivWithinAt.sub hwₜ.hasDerivWithinAt
  refine ⟨hdp.congr_deriv ?_,hdq.congr_deriv ?_⟩
  · rw [hdiv]
    simp only [p,q,fderiv_fun_sub hcₓ haₓ,sub_apply,map_sub]
    linarith only [h₀.1,h₁.1]
  · rw [hgrad,
      show derivWithin (fun s => v s x) (Ici 0) t =
        c t x • gradient (c t) x - fderiv ℝ (v t) x (v t x) from eq_sub_of_add_eq h₀.2,
      show derivWithin (fun s => w s x) (Ici 0) t =
        a t x • gradient (a t) x - fderiv ℝ (w t) x (w t x) from eq_sub_of_add_eq h₁.2]
    simp only [p,q,fderiv_fun_sub hvₓ hwₓ,sub_apply,map_sub,smul_sub,sub_smul]
    abel

end ChaplyginBlowup
