import ChaplyginBlowup.ExactPacketSlowHessianRegularity
import ChaplyginBlowup.SoundBackgroundOffShellResidual
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Third spatial derivatives of the actual slow enthalpy control one
label derivative of its Hessian after composition with the particle map. -/

noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem norm_fderiv_hessian_eq_third_derivative (p : Space → ℝ) (x : Space) :
    ‖fderiv ℝ (fderiv ℝ (gradient p)) x‖ = ‖iteratedFDeriv ℝ 3 p x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  change ‖iteratedFDeriv ℝ 2 ((toDual ℝ Space).symm ∘ fderiv ℝ p) x‖ = _
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,norm_iteratedFDeriv_fderiv]

private theorem norm_iteratedFDeriv_succ_slow_enthalpy
    (c : Space → ℝ) (hc : ContDiff ℝ ∞ c) {B μ : ℝ}
    (hB : 0 ≤ B) (x : Space) (n : ℕ)
    (cap : ∀ i ≤ n+1, ‖iteratedFDeriv ℝ i c x‖ ≤ B) :
    let p (y : Space) := (1-(c y)^2)/(2*μ^2)
    ‖iteratedFDeriv ℝ (n+1) p x‖ ≤ (2*μ^2)⁻¹*(2^(n+1)*B^2) := by
  intro p
  let g (y : Space) := c y*c y
  let k := -(2*μ^2)⁻¹
  let q (y : Space) := k • g y
  have eq : p = fun y => (2*μ^2)⁻¹+q y := by
    funext y
    simp only [p,q,k,g,div_eq_mul_inv,smul_eq_mul,pow_two]
    ring
  have deriv : fderiv ℝ p = fderiv ℝ q := by rw [eq]; funext y; exact fderiv_const_add _
  rw [← norm_iteratedFDeriv_fderiv (n := n),deriv,norm_iteratedFDeriv_fderiv (n := n)]
  have hSquare : ContDiff ℝ ∞ g := hc.mul hc
  have order : ((n+1:ℕ) : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl (n+1)
  have normQ : ‖iteratedFDeriv ℝ (n+1) q x‖ =
      (2*μ^2)⁻¹*‖iteratedFDeriv ℝ (n+1) g x‖ := by
    change ‖iteratedFDeriv ℝ (n+1) (k • g) x‖ = _
    rw [iteratedFDeriv_const_smul_apply (hSquare.contDiffAt.of_le order),norm_smul,
      show ‖k‖ = (2*μ^2)⁻¹ by
        simp only [k,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ 2*μ^2))]]
  have poly : ‖iteratedFDeriv ℝ (n+1) g x‖ ≤ 2^(n+1)*B^2 := calc
    _ ≤ ∑ j ∈ Finset.range (n+1+1), ((n+1).choose j:ℝ)*‖iteratedFDeriv ℝ j c x‖*
        ‖iteratedFDeriv ℝ (n+1-j) c x‖ := norm_iteratedFDeriv_mul_le hc hc x order
    _ ≤ ∑ j ∈ Finset.range (n+1+1), ((n+1).choose j:ℝ)*B*B := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (cap j (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)) (Nat.cast_nonneg _))
        (cap (n+1-j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by
      have choose_sum : (∑ j ∈ Finset.range (n+1+1), ((n+1).choose j:ℝ)) = (2:ℝ)^(n+1) := by
        exact_mod_cast Nat.sum_range_choose (n+1)
      rw [← Finset.sum_mul,← Finset.sum_mul,choose_sum,pow_two,mul_assoc]
  rw [normQ]
  exact mul_le_mul_of_nonneg_left poly (inv_nonneg.mpr (by positivity))

theorem norm_third_derivative_of_slow_enthalpy
    (c : Space → ℝ) (hc : ContDiff ℝ ∞ c) {B μ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (x : Space)
    (cap : ∀ n ≤ 3, ‖iteratedFDeriv ℝ n c x‖ ≤ B) :
    let p (y : Space) := (1-(c y)^2)/(2*μ^2)
    ‖fderiv ℝ (fderiv ℝ (gradient p)) x‖ ≤ 4*(μ^2)⁻¹*B^2 := by
  intro p
  rw [norm_fderiv_hessian_eq_third_derivative]
  exact (norm_iteratedFDeriv_succ_slow_enthalpy (μ := μ) c hc hB x 2 cap).trans_eq (by
    norm_num
    field_simp [hμ.ne']
    ring)

theorem norm_hessian_of_slow_enthalpy
    (c : Space → ℝ) (hc : ContDiff ℝ ∞ c) {B μ : ℝ}
    (hB : 0 ≤ B) (hμ : 0 < μ) (x : Space)
    (cap : ∀ n ≤ 2, ‖iteratedFDeriv ℝ n c x‖ ≤ B) :
    let p (y : Space) := (1-(c y)^2)/(2*μ^2)
    ‖fderiv ℝ (gradient p) x‖ ≤ 2*(μ^2)⁻¹*B^2 := by
  intro p
  rw [← norm_iteratedFDeriv_one]
  change ‖iteratedFDeriv ℝ 1 ((toDual ℝ Space).symm ∘ fderiv ℝ p) x‖ ≤ _
  rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,norm_iteratedFDeriv_fderiv]
  refine (norm_iteratedFDeriv_succ_slow_enthalpy (μ := μ) c hc hB x 1 cap).trans_eq ?_
  norm_num
  field_simp [hμ.ne']
  ring

end ChaplyginBlowup.Seed
