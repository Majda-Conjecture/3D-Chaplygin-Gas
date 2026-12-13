import ChaplyginBlowup.SoundSpeed
import ChaplyginBlowup.VectorPotential
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The acoustic energy and its local balance law, allowing one-sided time derivatives at the endpoints. -/
noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

def energy (c : ℝ) (v q : Space) (p : ℝ) : ℝ :=
  (1/2) * (c⁻¹ * ‖q‖^2 + c^3*p^2 - 2*p*⟪v,q⟫)

def vectorFlux (c : ℝ) (v q : Space) (p : ℝ) : Space := c⁻¹ • q - p • v

def scalarFlux (c : ℝ) (v q : Space) (p : ℝ) : ℝ := c^3*p - ⟪v,q⟫

/-- Coercivity uses the original subsonic hypothesis, with no smallness of c-1. -/
theorem subsonic_energy {c ν : ℝ} (hc : 0 < c) {v : Space} (hv : ‖v‖ ≤ ν*c) (q : Space) (p : ℝ) :
    (1-ν)/2 * (c⁻¹ * ‖q‖^2 + c^3*p^2) ≤ energy c v q p ∧
    energy c v q p ≤ (1+ν)/2 * (c⁻¹ * ‖q‖^2 + c^3*p^2) := by
  have hn : 0 ≤ ν := nonneg_of_mul_nonneg_left ((norm_nonneg v).trans hv) hc
  have hs : 0 ≤ ‖q‖^2 - 2*c^2 * |p| * ‖q‖ + c^4*p^2 := by
    have he : (‖q‖ - c^2 * |p|)^2 = ‖q‖^2 - 2*c^2 * |p| * ‖q‖ + c^4*p^2 := by
      rw [sub_sq,mul_pow,sq_abs]; ring
    exact he ▸ sq_nonneg _
  have hy : 2*c * |p| * ‖q‖ ≤ c⁻¹*‖q‖^2 + c^3*p^2 := by
    apply (mul_le_mul_iff_right₀ hc).mp
    have cancel (z : ℝ) : c * (c⁻¹*z) = z := by rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
    rw [mul_add,cancel]
    linarith only [hs]
  have hcross : |2*p*⟪v,q⟫| ≤ ν*(c⁻¹ * ‖q‖^2 + c^3*p^2) := by
    calc
      _ = 2 * |p| * |⟪v,q⟫| := by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ 2 * |p| * (‖v‖*‖q‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ 2 * |p| * (ν*c*‖q‖) := by gcongr
      _ = ν*(2*c * |p| * ‖q‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy hn
  obtain ⟨hlo,hhi⟩ := abs_le.mp hcross
  unfold energy
  constructor <;> linarith only [hlo,hhi]

theorem uniform_energy {cMin cMax ν : ℝ} (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax)
    (hn₀ : 0 ≤ ν) (hn₁ : ν < 1) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ (c : ℝ) (v q : Space) (p : ℝ),
      cMin ≤ c → c ≤ cMax → ‖v‖ ≤ ν*c →
      k*(‖q‖^2+p^2) ≤ energy c v q p ∧ energy c v q p ≤ K*(‖q‖^2+p^2) := by
  let a := min cMax⁻¹ (cMin^3)
  let A := max cMin⁻¹ (cMax^3)
  have ha : 0 < a := lt_min (inv_pos.mpr (h₀.trans_le h₁)) (pow_pos h₀ _)
  have hA : 0 < A := (inv_pos.mpr h₀).trans_le (le_max_left ..)
  refine ⟨(1-ν)/2*a,(1+ν)/2*A,mul_pos (div_pos (sub_pos.mpr hn₁) (by norm_num)) ha,
    mul_pos (by positivity) hA,?_⟩
  intro c v q p hc₁ hc₂ hv
  have hc := h₀.trans_le hc₁
  have hl : a*(‖q‖^2+p^2) ≤ c⁻¹*‖q‖^2+c^3*p^2 := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ((min_le_left ..).trans ((inv_le_inv₀ (hc.trans_le hc₂) hc).mpr hc₂)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ((min_le_right ..).trans (pow_le_pow_left₀ h₀.le hc₁ 3)) (sq_nonneg _))
  have hu : c⁻¹*‖q‖^2+c^3*p^2 ≤ A*(‖q‖^2+p^2) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (((inv_le_inv₀ hc h₀).mpr hc₁).trans (le_max_left ..)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hc.le hc₂ 3).trans (le_max_right ..)) (sq_nonneg _))
  rw [mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hl (by positivity [sub_pos.mpr hn₁])).trans (subsonic_energy hc hv q p).1,
    (subsonic_energy hc hv q p).2.trans (mul_le_mul_of_nonneg_left hu (by positivity))⟩

def coefficientRate (c dc : ℝ) (dv q : Space) (p : ℝ) : ℝ :=
  (1/2) * (-(dc/c^2)*‖q‖^2 + 3*c^2*dc*p^2 - 2*p*⟪dv,q⟫)

/-- Exact derivative of the acoustic energy with time-dependent coefficients. -/
theorem energy_derivative {c p : ℝ → ℝ} {v q : ℝ → Space} {I : Set ℝ} {t dc dp : ℝ} {dv dq : Space}
    (hc₀ : c t ≠ 0) (hc : HasDerivWithinAt c dc I t) (hv : HasDerivWithinAt v dv I t)
    (hq : HasDerivWithinAt q dq I t) (hp : HasDerivWithinAt p dp I t) :
    HasDerivWithinAt (fun s => energy (c s) (v s) (q s) (p s))
      (⟪vectorFlux (c t) (v t) (q t) (p t), dq⟫ + scalarFlux (c t) (v t) (q t) (p t) * dp +
       coefficientRate (c t) dc dv (q t) (p t)) I t := by
  have h := (((((hc.inv hc₀).mul hq.norm_sq).add ((hc.pow 3).mul (hp.pow 2))).sub
    ((hp.const_mul 2).mul (hv.inner ℝ hq))).const_mul (1/2))
  apply h.congr_deriv
  simp only [vectorFlux,scalarFlux,coefficientRate,inner_sub_left,real_inner_smul_left]
  norm_num
  ring

/-- Local energy balance for the two canonical equations. The flux divergence is
the physical spatial derivative. -/
theorem energy_balance {c p : ℝ → ℝ} {v q : ℝ → Space} {I : Set ℝ} {t dc G : ℝ} {dv : Space}
    {A : Space → Space} {b f : Space → ℝ} {x : Space} (hc₀ : c t ≠ 0)
    (hc : HasDerivWithinAt c dc I t) (hv : HasDerivWithinAt v dv I t)
    (hq : HasDerivWithinAt q (gradient b x + gradient f x) I t)
    (hp : HasDerivWithinAt p (divergence A x + G) I t)
    (hA : A x = vectorFlux (c t) (v t) (q t) (p t)) (hb : b x = scalarFlux (c t) (v t) (q t) (p t))
    (hb' : DifferentiableAt ℝ b x) (hA' : DifferentiableAt ℝ A x) :
    HasDerivWithinAt (fun s => energy (c s) (v s) (q s) (p s))
      (divergence (fun y => b y • A y) x + coefficientRate (c t) dc dv (q t) (p t)
        + ⟪A x, gradient f x⟫ + b x*G) I t := by
  apply (energy_derivative hc₀ hc hv hq hp).congr_deriv
  rw [← hA,← hb,inner_add_right, divergence_scalar_velocity hb' hA',← inner_gradient_left,
    real_inner_comm (gradient b x) (A x)]
  ring

/-- Integration on the whole space removes the flux divergence whenever its
components and their diagonal derivatives are integrable. -/
theorem integral_divergence_zero (J : Space → Space) (hJ : Differentiable ℝ J)
    (h₀ : ∀ i : Fin 3, Integrable (fun x => J x i) volume)
    (h₁ : ∀ i : Fin 3, Integrable (fun x => fderiv ℝ J x (axis i) i) volume) :
    (∫ x, divergence J x) = 0 := by
  have hcoord (i : Fin 3) (x : Space) : fderiv ℝ (fun z => J z i) x (axis i) = fderiv ℝ J x (axis i) i :=
    VectorPotential.fderiv_coordinate J x (hJ x) i (axis i)
  have hz (i : Fin 3) : (∫ x, fderiv ℝ J x (axis i) i) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := axis i)
      (f := fun _ : Space => (1:ℝ)) (g := fun x => J x i) (by simp)
      (by simpa only [one_mul,hcoord] using h₁ i) (by simpa only [one_mul] using h₀ i)
      (fun x _ => differentiableAt_const _) (fun x _ => ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).differentiableAt.comp x (hJ x)))
    simpa [hcoord] using h
  simp only [divergence,integral_finsetSum _ (fun i _ => h₁ i),hz,Finset.sum_const_zero]

end ChaplyginBlowup.Acoustic
