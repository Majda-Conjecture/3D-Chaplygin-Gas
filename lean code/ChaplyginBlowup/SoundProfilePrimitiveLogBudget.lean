import ChaplyginBlowup.SoundProfileShiftSumExponentialCost
import Mathlib.Algebra.Order.BigOperators.Group.List

/-! An explicit logarithmic envelope for the finite primitive constants
used by the completed profile. It retains a quantitative upper bound. -/

noncomputable section
namespace ChaplyginBlowup.Acoustic
open Ray

theorem finiteProfilePrimitiveLogBudget {a : ℝ} (ha : 0 ≤ a) (values : List ℝ) :
    let Ξ := a+Real.log (1+(values.map abs).sum)
    a ≤ Ξ ∧ (∀ x ∈ values, x ≤ Real.exp Ξ) ∧
      ∀ {U : ℝ}, 0 ≤ U → (∀ x ∈ values, |x| ≤ Real.exp U) →
        Ξ ≤ a+U+Real.log (1+(values.length:ℝ)) := by
  intro Ξ
  have hsum : 0 ≤ (values.map abs).sum := List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x,_,rfl⟩; exact abs_nonneg x)
  refine ⟨le_add_of_nonneg_right (Real.log_nonneg (le_add_of_nonneg_right hsum)),?_,?_⟩
  case refine_1 =>
    intro x hx
    have hxSum := List.single_le_sum (l := values.map abs)
      (by simp only [List.mem_map]; rintro _ ⟨y,_,rfl⟩; exact abs_nonneg y) |x|
      (List.mem_map.mpr ⟨x,hx,rfl⟩)
    dsimp only [Ξ]
    rw [Real.exp_add,Real.exp_log (by positivity : 0 < 1+(values.map abs).sum)]
    exact ((le_abs_self x).trans hxSum).trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp ha)))
  intro U hU hValues
  have sumBound : (values.map abs).sum ≤ (values.length:ℝ)*Real.exp U := by
    simpa only [List.map_const',List.sum_replicate,nsmul_eq_mul] using List.sum_le_sum hValues
  have total : 1+(values.map abs).sum ≤ Real.exp U*(1+(values.length:ℝ)) := by
    nlinarith only [Real.one_le_exp hU,sumBound]
  have logBound := Real.log_le_log (by positivity : 0 < 1+(values.map abs).sum) total
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp] at logBound
  exact (add_le_add (le_refl a) logBound).trans_eq (add_assoc _ _ _).symm

end ChaplyginBlowup.Acoustic
