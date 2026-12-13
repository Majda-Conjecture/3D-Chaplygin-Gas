import ChaplyginBlowup.DerivativeWeight
import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! At zero activation the phase is linear on the original spatial labels.
The genuine phase graph has first derivative at most one and its higher
derivatives vanish. This supplies the zero-window input to the same
closed-cylinder trace estimate. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed

open DerivativeWeight

theorem initial_linear_phase_graph_bound {A : ℝ} (hA : 0 ≤ A)
    (φ₀ : Space →L[ℝ] ℝ) (hφ₀ : ‖φ₀‖ ≤ 1)
    {φ : Space → ℝ} (hPhase : ∀ x, φ x = φ₀ x) :
    ContDiff ℝ ∞ φ ∧
    ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n (fun y : Space => (y,φ y)) x‖ ≤ weight n A 1 := by
  have hφ : φ = φ₀ := funext hPhase
  rw [hφ]
  refine ⟨φ₀.contDiff,?_⟩
  let L := (ContinuousLinearMap.id ℝ Space).prod φ₀
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro x
    change ‖(x,φ₀ x)‖ ≤ 1*‖x‖
    rw [Prod.norm_def,one_mul]
    exact max_le le_rfl (((φ₀.le_opNorm x).trans (mul_le_mul_of_nonneg_right hφ₀ (norm_nonneg _))).trans_eq (one_mul _))
  have deriv : fderiv ℝ (L : Space → Space × ℝ) = fun _ => L := funext (fun x => L.fderiv)
  intro n hn x
  change ‖iteratedFDeriv ℝ n (L : Space → Space × ℝ) x‖ ≤ weight n A 1
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_one,deriv]
      refine hL.trans ?_
      change 1 ≤ weight 1 A 1
      simpa only [weight,one_pow,Nat.factorial_one,Nat.cast_one,mul_one,one_mul] using Real.one_le_exp hA
    | succ n =>
      rw [← norm_iteratedFDeriv_fderiv,deriv,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),Pi.zero_apply,norm_zero]
      unfold weight
      positivity

end ChaplyginBlowup.Seed
