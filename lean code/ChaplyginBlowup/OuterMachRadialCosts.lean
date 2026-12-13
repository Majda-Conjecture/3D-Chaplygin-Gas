import ChaplyginBlowup.OuterUniformTailBudget
import ChaplyginBlowup.FixedMachTimeWindows

/-! A fixed bound for the first radial moment of each admissible update
sums to a uniform physical budget before any branch of the iteration is chosen. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Acoustic

def outerLayerRadialCost (K z : ℝ) (n : ℕ) : ℝ :=
  K*Real.exp (-(1/2:ℝ)*outerFastScale z n)

theorem eventually_outerLayerRadialCost_mach_budget {D K δ : ℝ}
    (hD : 0 < D) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      Summable (outerLayerRadialCost K z) ∧
        (∑' n, outerLayerRadialCost K z n) < δ*μ^2 := by
  have hRaw := eventually_outer_exponential_tail_polynomial_budget
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/2) (div_pos hδ hK) (2*D)
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  filter_upwards [hX.eventually hRaw,self_mem_nhdsWithin] with μ h hμ
  intro z
  have hμ₀ : 0 < μ := hμ
  let e (n : ℕ) := Real.exp (-(1/2:ℝ)*outerFastScale z n)
  have he : Summable e := h.1
  have hPow : (μ^(-1/D))^(2*D) = (μ^2)⁻¹ := by
    rw [← Real.rpow_mul hμ₀.le,show (-1/D)*(2*D) = -(2:ℝ) by field_simp [hD.ne'] <;> ring,
      Real.rpow_neg hμ₀.le,Real.rpow_two]
  have hSmall : (μ^2)⁻¹*(K*(∑' n, e n)) < δ := calc
    _ = ((μ^(-1/D))^(2*D)*(∑' n,e n))*K := by rw [hPow]; ring
    _ < δ := (lt_div_iff₀ hK).mp h.2
  refine ⟨he.mul_left K,?_⟩
  change (∑' n, K*e n) < δ*μ^2
  rw [tsum_mul_left]
  calc
    _ = μ^2*((μ^2)⁻¹*(K*(∑' n,e n))) := by field_simp [hμ₀.ne']
    _ < μ^2*δ := mul_lt_mul_of_pos_left hSmall (sq_pos_of_pos hμ₀)
    _ = _ := mul_comm _ _

end ChaplyginBlowup.Acoustic
