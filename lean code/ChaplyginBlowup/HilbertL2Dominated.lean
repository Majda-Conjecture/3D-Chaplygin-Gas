import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Real.Sqrt

/-! Strong L² convergence of actual equivalence classes from a common pointwise bound. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

set_option maxHeartbeats 1000000 in
/-- Time-slice convergence of a family of bounded errors may be integrated,
with any integrable majorant of their squares. -/
theorem tendsto_hilbertL2_zero_of_dominated (u : ℕ → Lp K 2 μ)
    (B : Ω → ℝ) (hB : Integrable B μ)
    (hBd : ∀ n, ∀ᵐ x ∂μ, ‖u n x‖ ^ 2 ≤ B x)
    (hLim : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (0:K))) :
    Tendsto u atTop (𝓝 0) := by
  let v (n : ℕ) (x : Ω) := ‖u n x‖ ^ 2
  have hm (n : ℕ) : AEStronglyMeasurable (v n) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (u n)).norm
  have hvB (n : ℕ) : ∀ᵐ x ∂μ, ‖v n x‖ ≤ B x := by
    filter_upwards [hBd n] with x hx
    rwa [show v n x = ‖u n x‖ ^ 2 from rfl,Real.norm_of_nonneg (sq_nonneg _)]
  have hv : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 ((0 : Ω → ℝ) x)) := by
    filter_upwards [hLim] with x hx
    simpa only [v,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),Pi.zero_apply] using hx.norm.pow 2
  have hI := tendsto_integral_of_dominated_convergence B hm hB hvB hv
  simp only [Pi.zero_apply,integral_zero] at hI
  have hN (n : ℕ) : ‖u n‖ = Real.sqrt (∫ x, v n x ∂μ) := by
    have hS : ‖u n‖ ^ 2 = ∫ x, v n x ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq,v]
    rw [← hS,Real.sqrt_sq (norm_nonneg _)]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simp only [sub_zero]
  simpa only [Function.comp_def,← hN,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0:ℝ)).comp hI

end ChaplyginBlowup
