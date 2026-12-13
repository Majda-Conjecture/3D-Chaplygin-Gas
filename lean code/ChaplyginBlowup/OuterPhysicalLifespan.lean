import ChaplyginBlowup.FixedMachTimeWindows

/-! Physical target times for the manuscript frame coefficients and their
common limiting lifespan at the chosen Mach number. -/

noncomputable section
open Filter Set Finset
open scoped Topology

namespace ChaplyginBlowup

/-- Insert the actual frame coefficients in each target delay and rescale
the whole nested family by the same Mach number. The lifespan bound follows
from the initial width before any limiting field is chosen. -/
theorem eventually_outer_physical_times_from_frames {D : ℝ} (hD : 0 < D) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ a β : ℕ → ℝ, (∀ n, a n ∈ Set.Icc (1/2) 2) →
        (∀ n, β n*(outerFrameScale z n)^2 ∈ Set.Icc (1/2) 2) →
        let Δ (n : ℕ) := outerFrameScale z (n+1)/Real.sqrt (β n*a n*outerShearSize z n)
        let τ (j : ℕ) := (∑ n ∈ Finset.range j, Δ n)/μ
        let S (j : ℕ) := τ j+6*outerSlowWidth z j/μ
        let T := (∑' n, Δ n)/μ
        2 ≤ z ∧ τ 0 = 0 ∧ StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧
          0 < T ∧ T ≤ μ⁻¹ ∧ outerSlowWidth z 0/(2*μ) ≤ T ∧
          T < 6*outerSlowWidth z 0/μ ∧
          (∀ j, τ j ∈ Set.Ico 0 T ∧ T-τ j ≤ 4*outerSlowWidth z j/μ ∧ T < S j) ∧
          ∀ j, S (j+1) < S j := by
  obtain ⟨Z,hZ,clock⟩ := Acoustic.exists_fixedMach_timeWindow_threshold_with_bounds
  have hScale := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hLarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hScale).eventually (eventually_ge_atTop Z)
  filter_upwards [hLarge,self_mem_nhdsWithin] with μ hLarge hμ
  intro z a β ha hβ Δ τ S T
  have hμpos : 0 < μ := hμ
  have hz : 2 ≤ z := hZ.trans hLarge
  have h := clock z hLarge (μ := 1) zero_lt_one a β ha hβ
  simp only [inv_one,one_mul] at h
  obtain ⟨_,hPositive,hLife,hMono,hTend,hWindow,hNest,hLower,hUpper,hTail⟩ := h
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hInc : StrictMono τ := fun _ _ h => div_lt_div_of_pos_right (hMono h) hμpos
  refine ⟨hz,hτ0,hInc,hTend.div_const μ,div_pos hPositive hμpos,?_,?_,
    div_lt_div_of_pos_right hUpper hμpos,?_,?_⟩
  · simpa only [one_div] using (div_le_div_of_nonneg_right hLife hμpos.le)
  · simpa only [div_div] using (div_le_div_of_nonneg_right hLower hμpos.le)
  · intro j
    obtain ⟨hj,_,hStop⟩ := hWindow j
    refine ⟨⟨hτ0 ▸ hInc.monotone (Nat.zero_le j),div_lt_div_of_pos_right hj.2 hμpos⟩,?_,?_⟩
    · simpa only [sub_div] using (div_le_div_of_nonneg_right (hTail j) hμpos.le)
    · simpa only [add_div] using (div_lt_div_of_pos_right hStop hμpos)
  · intro j
    simpa only [add_div] using (div_lt_div_of_pos_right (hNest j) hμpos)

end ChaplyginBlowup
