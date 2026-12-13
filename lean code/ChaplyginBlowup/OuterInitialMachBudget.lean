import ChaplyginBlowup.OuterUniformTailBudget

/-! Mach-uniform conversion of the actual seed and reference-frequency costs
in the compact initial bound. The seed and outer-layer frequencies have
different definitions and are kept separate. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Acoustic

/-- At the manuscript scale x₀=μ^(-1/D), four copies of the initial
old-window tail are absorbed by μ² uniformly for all sufficiently small μ. -/
theorem eventually_outer_initial_frequency_at_mach {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, 4*(outerLayerFrequency ((μ^(-1/D))^(1/4:ℝ)) 0)⁻¹ ≤ μ^2 := by
  have hScale := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hSmall := hScale.eventually (eventually_outerLayerFrequency_initial_budget D
    (by norm_num : (0:ℝ) < 1/4))
  filter_upwards [hSmall, (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)] with μ hμ hPos
  have hp : (μ^(-1/D))^(-D) = μ := by
    rw [← Real.rpow_mul (le_of_lt hPos),show -1/D*(-D) = 1 by field_simp [hD.ne'],Real.rpow_one]
  rw [hp] at hμ
  have hFirst := hμ.1.le_tsum 0 (fun n _ => inv_nonneg.mpr (Real.exp_pos _).le)
  linarith only [hFirst,hμ.2]

/-- Convert a seed estimate for velocity and sound at the original seed
frequency into the Mach exponent consumed by the quantitative construction. -/
theorem exists_uniform_compact_initial_budget {s η R D K A : ℝ}
    (hη : 0 < η) (hR : 0 < R) (hD : 0 < D) (hs : s/R ≤ η/(1+η)) (hK : 0 < K) (hA : 0 ≤ A) :
    ∃ C μ₀ : ℝ, 0 < C ∧ 0 < μ₀ ∧ μ₀ ≤ 1 ∧ ∀ {μ : ℝ}, 0 < μ → μ ≤ μ₀ →
      ∀ {size : ℝ}, size ≤ A*(μ*(μ^(-1/R))^s+μ^2) →
        K*(size+4*(outerLayerFrequency ((μ^(-1/D))^(1/4:ℝ)) 0)⁻¹)+μ^2/2 ≤
          C*μ^(1/(1+η)) := by
  obtain ⟨r,hr,hTail⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_outer_initial_frequency_at_mach hD)
  let B := K*(A+1)+1
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨2*B,min r 1,mul_pos zero_lt_two hB,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro μ hμ hμr size hSize
  let cost := μ*(μ^(-1/R))^s+μ^2
  have hPositive : 0 ≤ μ*(μ^(-1/R))^s := mul_nonneg hμ.le (Real.rpow_nonneg (Real.rpow_nonneg hμ.le _) _)
  have hSq : μ^2 ≤ cost := le_add_of_nonneg_left hPositive
  have hTail' : 4*(outerLayerFrequency ((μ^(-1/D))^(1/4:ℝ)) 0)⁻¹ ≤ μ^2 :=
    hTail ⟨hμ,hμr.trans (min_le_left _ _)⟩
  have hCost := seed_frequency_smallness hμ (hμr.trans (min_le_right _ _)) hη hR hs
  calc
    _ ≤ K*(A*cost+cost)+cost := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hSize (hTail'.trans hSq)) hK.le)
      ((half_le_self (sq_nonneg μ)).trans hSq)
    _ = B*cost := by dsimp only [B]; ring
    _ ≤ B*(2*μ^(1/(1+η))) := mul_le_mul_of_nonneg_left hCost hB.le
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
