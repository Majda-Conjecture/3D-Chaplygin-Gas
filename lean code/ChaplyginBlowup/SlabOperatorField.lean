import ChaplyginBlowup.TimeSpaceOperatorField

/-! Actual bounded operator multipliers over a time slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α}

/-- A coefficient with bounded measurable spatial slices and uniform Lipschitz
variation in time acts by pointwise multiplication on the Bochner space. -/
theorem exists_slabOperator {T C : ℝ} (hC : 0 ≤ C)
    (A : ℝ → α → E →L[ℝ] F)
    (hmeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (A t) μ)
    (hb : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, ‖A t x‖ ≤ C)
    {L : ℝ≥0} (hlip : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂μ, ‖A s x - A t x‖ ≤ L * dist s t) :
    ∃ M : TimeL2 T (Lp E 2 μ) →L[ℝ] TimeL2 T (Lp F 2 μ), ‖M‖ ≤ C ∧
      ∀ u : TimeL2 T (Lp E 2 μ), ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, (M u t) x = A t x (u t x) := by
  let B (t : ℝ) (x : α) := if t ∈ Icc 0 T then A t x else 0
  have hA (t : ℝ) (ht : t ∈ Icc 0 T) (x : α) : B t x = A t x := if_pos ht
  have hB (t : ℝ) : MemLp (B t) ∞ μ := by
    by_cases ht : t ∈ Icc 0 T
    · simpa only [B, if_pos ht] using memLp_top_of_bound (hmeas t ht) C (hb t ht)
    · simpa only [B, if_neg ht] using (memLp_top_const (μ := μ) (0 : E →L[ℝ] F))
  have hL : LipschitzOnWith L (spatialCoefficient B hB) (Ioc 0 T) := by
    apply spatialCoefficient_lipschitzOnWith
    intro s hs t ht
    filter_upwards [hlip s (Ioc_subset_Icc_self hs) t (Ioc_subset_Icc_self ht)] with x hx
    rwa [hA s (Ioc_subset_Icc_self hs), hA t (Ioc_subset_Icc_self ht)]
  have htime : MemLp (spatialCoefficient B hB) ∞ (timeMeasure T) :=
    spatialCoefficient_memLp_time B hB hL.continuousOn hC (fun t ht =>
      (hb t (Ioc_subset_Icc_self ht)).mono fun x hx => (hA t (Ioc_subset_Icc_self ht) x).symm ▸ hx)
  let M := spaceTimeCoefficient B hB htime
  have hM (u : TimeL2 T (Lp E 2 μ)) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, (M u t) x = A t x (u t x) := by
    filter_upwards [spaceTimeCoefficient_ae B hB htime u, ae_restrict_mem measurableSet_Ioc] with t ht hs
    change (M u) t = _ at ht
    rw [ht]
    unfold spatialCoefficient
    filter_upwards [operatorFieldOnL2_ae μ ((hB t).toLp (B t)) (u t), (hB t).coeFn_toLp] with x hx hBx
    rw [hx, hBx, hA t (Ioc_subset_Icc_self hs)]
  refine ⟨M, M.opNorm_le_bound hC ?_, hM⟩
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM u, ae_restrict_mem measurableSet_Ioc] with t ht hs
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht, hb t (Ioc_subset_Icc_self hs)] with x hx hnorm
  exact hx ▸ (A t x).le_of_opNorm_le hnorm _

/-- A pointwise upper bound for a signed quadratic form persists in the
nested Hilbert norm. -/
theorem slabOperator_quadratic_le {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {T k : ℝ} (A : ℝ → α → G →L[ℝ] G)
    (M : TimeL2 T (Lp G 2 μ) →L[ℝ] TimeL2 T (Lp G 2 μ))
    (hM : ∀ u : TimeL2 T (Lp G 2 μ), ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, (M u t) x = A t x (u t x))
    (hk : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂μ, ∀ q : G, ⟪A t x q, q⟫ ≤ k * ‖q‖ ^ 2)
    (u : TimeL2 T (Lp G 2 μ)) : ⟪M u, u⟫ ≤ k * ‖u‖ ^ 2 := by
  have hb : ∀ᵐ t ∂timeMeasure T, ⟪(M u) t, u t⟫ ≤ k * ⟪u t, u t⟫ := by
    filter_upwards [hM u, hk] with t ht hkt
    rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) ((M u) t) (u t))
      ((L2.integrable_inner (𝕜 := ℝ) (u t) (u t)).const_mul k)
    filter_upwards [ht, hkt] with x hx hkx
    rw [hx, real_inner_self_eq_norm_sq]
    exact hkx _
  calc
    _ = ∫ t, ⟪(M u) t, u t⟫ ∂timeMeasure T := L2.inner_def _ _
    _ ≤ ∫ t, k * ⟪u t, u t⟫ ∂timeMeasure T :=
      integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) (M u) u)
        ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul k) hb
    _ = _ := by rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]

end ChaplyginBlowup.TimeSobolev
