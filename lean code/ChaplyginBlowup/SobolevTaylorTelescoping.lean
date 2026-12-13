import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Taylor's telescoping identity with the true line-segment average of
the derivative, valid for vector-valued functions. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap

namespace ChaplyginBlowup.Sobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def taylorSegmentAverage (G : E → F) (u v : E) : E →L[ℝ] F :=
  ∫ a in (0:ℝ)..1, fderiv ℝ G (u+a • v)

/-- The coefficient at each dyadic step is the average of the actual
derivative along the segment between the consecutive partial sums. -/
theorem taylorSegmentAverage_apply (G : E → F) (hG : ContDiff ℝ 1 G) (u v : E) :
    taylorSegmentAverage G u v v = G (u+v)-G u := by
  let way (a : ℝ) := u+a • v
  have dWay (a : ℝ) : HasDerivAt way v a := by
    simpa only [way,one_smul] using ((hasDerivAt_id' a).smul_const v).const_add u
  have hCont : Continuous (fun a : ℝ => fderiv ℝ G (way a)) :=
    (hG.continuous_fderiv one_ne_zero).comp (continuous_const.add (continuous_id.smul continuous_const))
  let eval := ContinuousLinearMap.apply ℝ F v
  have hInt := hCont.intervalIntegrable (μ := volume) (0:ℝ) 1
  have dG (a : ℝ) : HasDerivAt (G ∘ way) (fderiv ℝ G (way a) v) a :=
    ((hG.differentiable one_ne_zero (way a)).hasFDerivAt).comp_hasDerivAt a (dWay a)
  change eval (∫ a in (0:ℝ)..1, fderiv ℝ G (way a)) = _
  rw [← eval.intervalIntegral_comp_comm hInt]
  change (∫ a in (0:ℝ)..1, fderiv ℝ G (way a) v) = _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => dG a)
    ((eval.continuous.comp hCont).intervalIntegrable (0:ℝ) 1)
  simpa only [Function.comp_apply,way,one_smul,zero_smul,add_zero] using h

omit [CompleteSpace F] in
theorem norm_taylorSegmentAverage_le (G : E → F) {D : ℝ} (u v : E)
    (hD : ∀ a ∈ Icc (0:ℝ) 1, ‖fderiv ℝ G (u+a • v)‖ ≤ D) :
    ‖taylorSegmentAverage G u v‖ ≤ D := by
  unfold taylorSegmentAverage
  have hAe : ∀ᵐ a : ℝ, a ∈ Ioc (0:ℝ) 1 → ‖fderiv ℝ G (u+a • v)‖ ≤ D :=
    Filter.Eventually.of_forall fun a ha => hD a (Ioc_subset_Icc_self ha)
  have estimate := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0:ℝ) ≤ 1)
    hAe (intervalIntegrable_const (c := D))
  simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using estimate

theorem taylorSegmentAverage_sum_eq_sub (G : E → F) (hG : ContDiff ℝ 1 G) (S : ℕ → E) (N : ℕ) :
    (∑ j ∈ Finset.range N, taylorSegmentAverage G (S j) (S (j+1)-S j) (S (j+1)-S j)) =
      G (S N)-G (S 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ,ih,taylorSegmentAverage_apply G hG,
        show S N+(S (N+1)-S N) = S (N+1) by abel]
      abel

end ChaplyginBlowup.Sobolev
