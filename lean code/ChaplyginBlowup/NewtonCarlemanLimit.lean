import ChaplyginBlowup.NewtonCorrectionLimit
import ChaplyginBlowup.NewtonCarlemanControl
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Sum each Newton correction in all the finite-order spaces and identify
the limits by the inclusions into the space of the residual equation. -/

noncomputable section

open scoped ENNReal
namespace ChaplyginBlowup.Newton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A summable correction budget at one common radius bounds the same
limit at every Sobolev order. At each order the limit is formed in the
complete higher-order space and mapped back to the original correction. -/
theorem carleman_bound_of_hasSum_of_lifts
    (H : ℕ → Type*) [∀ m, NormedAddCommGroup (H m)]
    [∀ m, NormedSpace ℝ (H m)] [∀ m, CompleteSpace (H m)]
    (inclusion : ∀ m, H m →L[ℝ] E)
    {A radius freq : ℝ} (hA : 0 ≤ A) (hSmall : Real.exp (-A) ≤ 1/2)
    (hFreq : 0 < freq) {h : ℕ → E} {limit : E} (hsum : HasSum h limit)
    (lift : ∀ (_ : ℕ) m, H m) (hLift : ∀ n m, inclusion m (lift n m) = h n)
    (hBound : ∀ n, carlemanNorm radius freq (fun m => ENNReal.ofReal ‖lift n m‖) ≤
      ENNReal.ofReal (Real.exp (-((2:ℝ)^n*A)))) :
    ∃ result : ∀ m, H m, (∀ m, inclusion m (result m) = limit) ∧
      carlemanNorm radius freq (fun m => ENNReal.ofReal ‖result m‖) ≤
        ENNReal.ofReal (2*Real.exp (-A)) := by
  let budget (n : ℕ) := Real.exp (-((2:ℝ)^n*A))
  let w (m : ℕ) := DerivativeWeight.weight m radius freq
  have hw (m : ℕ) : 0 ≤ w m := by
    dsimp only [w,DerivativeWeight.weight]
    positivity
  obtain ⟨hBudget,hTotal⟩ := correction_budget hA hSmall
  have hBoundM (n m : ℕ) : ‖lift n m‖ ≤ budget n*w m := by
    have hm := (carlemanNorm_le_iff hFreq).mp (hBound n) m
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_nonneg _) (hw m))).mp hm
  have hSumLift (m : ℕ) : Summable (fun n => lift n m) :=
    Summable.of_norm_bounded (hBudget.mul_right (w m)) (fun n => hBoundM n m)
  let result (m : ℕ) := ∑' n, lift n m
  refine ⟨result, ?_, (carlemanNorm_le_iff hFreq).mpr ?_⟩
  · intro m
    have h := (inclusion m).hasSum (hSumLift m).hasSum
    simp only [hLift] at h
    exact h.unique hsum
  · intro m
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.exp (-A))]
    apply ENNReal.ofReal_le_ofReal
    have hBudgetM := (hBudget.hasSum.mul_right (w m))
    exact (tsum_of_norm_bounded hBudgetM (fun n => hBoundM n m)).trans
      (mul_le_mul_of_nonneg_right hTotal (hw m))

end ChaplyginBlowup.Newton
