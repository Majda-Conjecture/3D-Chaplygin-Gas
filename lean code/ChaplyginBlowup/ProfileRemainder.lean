import ChaplyginBlowup.SoundProfileExpansion

/-! Group the finite terms of the oscillatory residual by their powers of the
inverse frequency. The bound applies after the lower-order equations cancel
each coefficient, including the sums of quadratic terms at the same order. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

theorem finite_profile_remainder_le {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (order : ι → ℕ) (coefficient : ι → E)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) (N : ℕ)
    (hCancel : ∀ k < N, (∑ i ∈ s.filter (fun i => order i = k), coefficient i) = 0) :
    ‖∑ i ∈ s, r ^ order i • coefficient i‖ ≤ r ^ N * ∑ i ∈ s, ‖coefficient i‖ := by
  classical
  let low := s.filter (fun i => order i < N)
  let high := s.filter (fun i => ¬ order i < N)
  let term (i : ι) := r ^ order i • coefficient i
  have hOrder (i : ι) (hi : i ∈ low) : order i ∈ Finset.range N :=
    Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have hLow : (∑ i ∈ low, term i) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to hOrder term]
    apply Finset.sum_eq_zero
    intro k hk
    have hkN := Finset.mem_range.mp hk
    have hFiber : low.filter (fun i => order i = k) = s.filter (fun i => order i = k) := by
      ext i
      simp only [low, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, h.2.symm ▸ hkN⟩, h.2⟩⟩
    rw [hFiber]
    calc
      _ = ∑ i ∈ s.filter (fun i => order i = k), r ^ k • coefficient i := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [term]
        rw [(Finset.mem_filter.mp hi).2]
      _ = r ^ k • ∑ i ∈ s.filter (fun i => order i = k), coefficient i :=
        (Finset.smul_sum ..).symm
      _ = 0 := by rw [hCancel k hkN,smul_zero]
  have hSplit : (∑ i ∈ low, term i) + (∑ i ∈ high, term i) = ∑ i ∈ s, term i :=
    Finset.sum_filter_add_sum_filter_not s (fun i => order i < N) term
  rw [hLow,zero_add] at hSplit
  have hTerm (i : ι) (hi : i ∈ high) : ‖term i‖ ≤ r ^ N * ‖coefficient i‖ := by
    have hNi : N ≤ order i := Nat.le_of_not_gt (Finset.mem_filter.mp hi).2
    have hPow : r ^ order i ≤ r ^ N := by
      rw [← Nat.add_sub_of_le hNi, pow_add]
      calc
        _ ≤ r ^ N * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr₁) (pow_nonneg hr _)
        _ = _ := mul_one _
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_mul_of_nonneg_right hPow (norm_nonneg _)
  change ‖∑ i ∈ s, term i‖ ≤ _
  rw [← hSplit]
  calc
    _ ≤ ∑ i ∈ high, ‖term i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ high, r ^ N * ‖coefficient i‖ := Finset.sum_le_sum hTerm
    _ = r ^ N * ∑ i ∈ high, ‖coefficient i‖ := (Finset.mul_sum ..).symm
    _ ≤ r ^ N * ∑ i ∈ s, ‖coefficient i‖ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _)
      (pow_nonneg hr _)

end ChaplyginBlowup.Acoustic
