import ChaplyginBlowup.NewtonBounds
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-! Sum the actual Newton corrections in the limiting radius. The same
closed linear constraint and the zero residual pass to the limit. -/

noncomputable section
open Filter
open scoped BigOperators Topology
namespace ChaplyginBlowup.Newton

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Summing the actual steps in the limiting norm preserves the selected
linear constraint and the equation whose residual tends to zero. -/
theorem correction_limit_of_residual_decay {A : ℝ} (hA : 0 ≤ A)
    (hSmall : Real.exp (-A) ≤ 1/2)
    (Φ : E → F) (hΦ : Continuous Φ) (L : E →L[ℝ] G) (h : ℕ → E)
    (hL : ∀ n, L (h n) = 0)
    (hCorr : ∀ n, ‖h n‖ ≤ Real.exp (-((2:ℝ)^n*A))) :
    let z (n : ℕ) := ∑ i ∈ Finset.range n, h i
    (∀ n, ‖Φ (z n)‖ ≤ Real.exp (-((2:ℝ)^n*A))) →
    let zLimit := ∑' n, h n
    HasSum h zLimit ∧ Tendsto z atTop (𝓝 zLimit) ∧ Φ zLimit = 0 ∧ L zLimit = 0 ∧
    ‖zLimit‖ ≤ 2*Real.exp (-A) := by
  intro z hRle zLimit
  obtain ⟨hb,hBudget⟩ := correction_budget hA hSmall
  have hNormSum := Summable.of_nonneg_of_le (fun n => norm_nonneg (h n)) hCorr hb
  have hs : Summable h := Summable.of_norm_bounded hb hCorr
  have hZ : Tendsto z atTop (𝓝 zLimit) := hs.hasSum.tendsto_sum_nat
  have hR : Tendsto (fun n => ‖Φ (z n)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb.tendsto_atTop_zero
      (fun n => norm_nonneg (Φ (z n))) hRle
  have hPhiT : Tendsto (fun n => ‖Φ (z n)‖) atTop (𝓝 ‖Φ zLimit‖) :=
    ((hΦ.continuousAt (x := zLimit)).tendsto.comp hZ).norm
  have hPhi : Φ zLimit = 0 := norm_eq_zero.mp (tendsto_nhds_unique hPhiT hR)
  have hLZ (n : ℕ) : L (z n) = 0 := by
    simp only [z,map_sum,hL,Finset.sum_const_zero]
  have hL0 : L zLimit = 0 := by
    have hT : Tendsto (fun n => L (z n)) atTop (𝓝 (L zLimit)) := L.continuous.continuousAt.tendsto.comp hZ
    have hT₀ : Tendsto (fun n => L (z n)) atTop (𝓝 (0:G)) := by
      simpa only [hLZ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:G)) atTop (𝓝 0))
    exact tendsto_nhds_unique hT hT₀
  exact ⟨hs.hasSum,hZ,hPhi,hL0,
    (norm_tsum_le_tsum_norm hNormSum).trans ((hNormSum.tsum_le_tsum hCorr hb).trans hBudget)⟩

/-- The scalar residual recurrence verifies the decay of the same iterates. -/
theorem correction_limit_of_residual_recursion {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSmall : Real.exp (-A) ≤ 1/2)
    (Φ : E → F) (hΦ : Continuous Φ) (L : E →L[ℝ] G) (h : ℕ → E)
    (hL : ∀ n, L (h n) = 0)
    (hCorr : ∀ n, ‖h n‖ ≤ Real.exp (-((2:ℝ)^n*A))) :
    let z (n : ℕ) := ∑ i ∈ Finset.range n, h i
    let r (n : ℕ) := ‖Φ (z n)‖
    r 0 ≤ Real.exp (-A-B) →
    (∀ n, r (n+1) ≤ Real.exp ((2-Real.sqrt 2)*B*Real.sqrt 2^n)*r n^2) →
    let zLimit := ∑' n, h n
    HasSum h zLimit ∧ Tendsto z atTop (𝓝 zLimit) ∧ Φ zLimit = 0 ∧ L zLimit = 0 ∧
    ‖zLimit‖ ≤ 2*Real.exp (-A) := by
  intro z r h0 hStep zLimit
  have hUpper := residual_bound (fun n => norm_nonneg (Φ (z n))) h0 hStep
  apply correction_limit_of_residual_decay hA hSmall Φ hΦ L h hL hCorr
  intro n
  exact (hUpper n).trans (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 2) n) hB)))

end ChaplyginBlowup.Newton
