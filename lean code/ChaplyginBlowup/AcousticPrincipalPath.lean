import ChaplyginBlowup.AcousticLowerCoefficient
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! The actual principal acoustic matrices act continuously on the energy space. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

theorem acousticPrincipal_coefficient_memLp (e : Space) {c : Space → ℝ} {v : Space → Space}
    (hc : Continuous c) (hv : Continuous v) {C V : ℝ}
    (hC : ∀ x, |c x| ≤ C) (hV : ∀ x, ‖v x‖ ≤ V) :
    MemLp (fun x => acousticPrincipal e (c x) (v x)) ∞ (volume : Measure Space) := by
  have hCont : Continuous (fun x => acousticPrincipal e (c x) (v x)) :=
    (acousticPrincipal_contDiff (n := 0) e (contDiff_zero.2 hc) (contDiff_zero.2 hv)).continuous
  apply memLp_top_of_bound hCont.aestronglyMeasurable ((V+C)*‖e‖)
  exact Eventually.of_forall fun x => (acousticPrincipal_norm_le e (c x) (v x)).trans
    (mul_le_mul_of_nonneg_right (add_le_add (hV x) (hC x)) (norm_nonneg _))

theorem acousticPrincipal_coefficient_norm_le (e : Space) {c : Space → ℝ} {v : Space → Space}
    (h : MemLp (fun x => acousticPrincipal e (c x) (v x)) ∞ (volume : Measure Space))
    {C V : ℝ} (hC : ∀ x, |c x| ≤ C) (hV : ∀ x, ‖v x‖ ≤ V) :
    ‖spatialCoefficientL2 h‖ ≤ (V+C)*‖e‖ := by
  have h₀ : 0 ≤ V+C := (add_nonneg (norm_nonneg (v 0)) (abs_nonneg (c 0))).trans
    (add_le_add (hV 0) (hC 0))
  apply spatialCoefficientL2_norm_le h (mul_nonneg h₀ (norm_nonneg _))
  exact Eventually.of_forall fun x => (acousticPrincipal_norm_le e (c x) (v x)).trans
    (mul_le_mul_of_nonneg_right (add_le_add (hV x) (hC x)) (norm_nonneg _))

set_option maxHeartbeats 1400000 in
/-- Uniform time moduli of the physical fields imply an operator-norm
modulus for each principal matrix on the genuine spatial energy space. -/
theorem acousticPrincipal_coefficient_lipschitzOn {I : Set ℝ} (e : Space)
    {c : ℝ → Space → ℝ} {v : ℝ → Space → Space}
    (h : ∀ t, MemLp (fun x => acousticPrincipal e (c t x) (v t x)) ∞ (volume : Measure Space))
    {Lc Lv : ℝ≥0}
    (hc : ∀ t ∈ I, ∀ s ∈ I, ∀ x, |c t x - c s x| ≤ Lc * dist t s)
    (hv : ∀ t ∈ I, ∀ s ∈ I, ∀ x, ‖v t x - v s x‖ ≤ Lv * dist t s) :
    LipschitzOnWith ((Lv + Lc) * ‖e‖₊) (fun t => spatialCoefficientL2 (h t)) I := by
  apply spatialCoefficientL2_lipschitzOn h
  intro t ht s hs
  exact Eventually.of_forall fun x => calc
    _ = ‖acousticPrincipal e (c t x-c s x) (v t x-v s x)‖ := by rw [acousticPrincipal_sub]
    _ ≤ (‖v t x-v s x‖ + |c t x-c s x|)*‖e‖ := acousticPrincipal_norm_le e _ _
    _ ≤ (Lv * dist t s + Lc * dist t s) * ‖e‖ :=
      mul_le_mul_of_nonneg_right (add_le_add (hv t ht s hs x) (hc t ht s hs x)) (norm_nonneg _)
    _ = _ := by push_cast; ring

end ChaplyginBlowup.Acoustic
