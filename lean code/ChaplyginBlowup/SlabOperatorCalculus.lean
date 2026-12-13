import ChaplyginBlowup.SpatialOperatorDerivative

/-! Lifting a real time derivative of pointwise operators to the spatial (L²) norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal

namespace ChaplyginBlowup.TimeSobolev

variable {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α}

set_option maxHeartbeats 1100000 in
/-- The two actual spatial multipliers and their operator-norm time derivative. -/
theorem exists_spatialOperators_of_uniform_derivative {T C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A B : ℝ → α → E →L[ℝ] F)
    (hAm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (A t) μ)
    (hBm : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (B t) μ)
    (hAb : ∀ t ∈ Icc 0 T, ∀ a, ‖A t a‖ ≤ C)
    (hBb : ∀ t ∈ Icc 0 T, ∀ a, ‖B t a‖ ≤ D)
    (hDiff : ∀ t ∈ Icc 0 T, ∀ a, HasDerivAt (fun s => A s a) (B t a) t)
    {L : ℝ≥0} (hLip : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ a, ‖B t a - B s a‖ ≤ L * ‖t - s‖) :
    ∃ P Q : ℝ → Lp E 2 μ →L[ℝ] Lp F 2 μ,
      ContinuousOn P (Icc 0 T) ∧ ContinuousOn Q (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt P (Q t) t) ∧
      (∀ t ∈ Icc 0 T, ‖P t‖ ≤ C ∧ ‖Q t‖ ≤ D) ∧
      ∀ t ∈ Icc 0 T, ∀ f : Lp E 2 μ,
        ∀ᵐ a ∂μ, P t f a = A t a (f a) ∧ Q t f a = B t a (f a) := by
  let A₀ (t : ℝ) (a : α) := if t ∈ Icc 0 T then A t a else 0
  let B₀ (t : ℝ) (a : α) := if t ∈ Icc 0 T then B t a else 0
  have hAeq (t : ℝ) (ht : t ∈ Icc 0 T) (a : α) : A₀ t a = A t a := if_pos ht
  have hBeq (t : ℝ) (ht : t ∈ Icc 0 T) (a : α) : B₀ t a = B t a := if_pos ht
  have hA (t : ℝ) : MemLp (A₀ t) ∞ μ := by
    by_cases ht : t ∈ Icc 0 T
    · simpa only [A₀, if_pos ht] using memLp_top_of_bound (hAm t ht) C (Eventually.of_forall (hAb t ht))
    · simpa only [A₀, if_neg ht] using (memLp_top_const (μ := μ) (0 : E →L[ℝ] F))
  have hB (t : ℝ) : MemLp (B₀ t) ∞ μ := by
    by_cases ht : t ∈ Icc 0 T
    · simpa only [B₀, if_pos ht] using memLp_top_of_bound (hBm t ht) D (Eventually.of_forall (hBb t ht))
    · simpa only [B₀, if_neg ht] using (memLp_top_const (μ := μ) (0 : E →L[ℝ] F))
  let P := spatialCoefficient A₀ hA
  let Q := spatialCoefficient B₀ hB
  have hD₀ (t : ℝ) (ht : t ∈ Icc 0 T) (a : α) :
      HasDerivWithinAt (fun s => A₀ s a) (B₀ t a) (Icc 0 T) t := by
    rw [hBeq t ht a]
    exact (hDiff t ht a).hasDerivWithinAt.congr (fun s hs => hAeq s hs a) (hAeq t ht a)
  have hQB (t : ℝ) (ht : t ∈ Icc 0 T) (a : α) : ‖B₀ t a‖ ≤ D := by
    rw [hBeq t ht a]
    exact hBb t ht a
  have hBdiff (s : ℝ) (hs : s ∈ Icc 0 T) (t : ℝ) (ht : t ∈ Icc 0 T) (a : α) :
      ‖B₀ s a - B₀ t a‖ ≤ L * ‖s - t‖ := by
    rw [hBeq s hs a, hBeq t ht a]
    exact hLip s hs t ht a
  let derivativeBound : ℝ≥0 := ⟨D, hD⟩
  have hPc : ContinuousOn P (Icc 0 T) := by
    refine (spatialCoefficient_lipschitzOnWith (L := derivativeBound) A₀ hA ?_).continuousOn
    intro s hs t ht
    filter_upwards with a
    rw [dist_eq_norm]
    exact (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r hr => hD₀ r hr a)
      (fun r hr => hQB r hr a) ht hs
  have hQc : ContinuousOn Q (Icc 0 T) := by
    refine (spatialCoefficient_lipschitzOnWith (L := L) B₀ hB ?_).continuousOn
    intro s hs t ht
    exact Eventually.of_forall fun a => by simpa only [dist_eq_norm] using hBdiff s hs t ht a
  refine ⟨P, Q, hPc, hQc, fun t ht =>
    spatialCoefficient_hasDerivAt_of_uniform ht L.coe_nonneg A₀ B₀ hA hB hD₀ hBdiff, ?_, ?_⟩
  · intro t ht
    have hp : ∀ᵐ a ∂μ, ‖A₀ t a‖ ≤ C := Eventually.of_forall fun a => by
      rw [hAeq t ht a]
      exact hAb t ht a
    exact ⟨spatialCoefficient_norm_le A₀ hA t hC hp,
      spatialCoefficient_norm_le B₀ hB t hD (Eventually.of_forall (hQB t ht))⟩
  · intro t ht f
    unfold P Q spatialCoefficient
    filter_upwards [operatorFieldOnL2_ae μ ((hA t).toLp _) f, operatorFieldOnL2_ae μ ((hB t).toLp _) f,
      (hA t).coeFn_toLp, (hB t).coeFn_toLp] with a ha hb ha' hb'
    exact ⟨ha.trans (congrArg (fun M : E →L[ℝ] F => M (f a)) (ha'.trans (hAeq t ht a))),
      hb.trans (congrArg (fun M : E →L[ℝ] F => M (f a)) (hb'.trans (hBeq t ht a)))⟩

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An operator family continuous on the closed slab acts on real Bochner (L²). -/
theorem exists_timeOperator_action {T : ℝ} (P : ℝ → G →L[ℝ] H) (hP : ContinuousOn P (Icc 0 T)) :
    ∃ M : TimeL2 T G →L[ℝ] TimeL2 T H,
      ∀ f : TimeL2 T G, (M f : ℝ → H) =ᵐ[timeMeasure T] fun t => P t (f t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  have hm : MemLp P ∞ (timeMeasure T) := by
    apply memLp_top_of_bound ((hP.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  refine ⟨operatorFieldOnL2 (timeMeasure T) (hm.toLp P), fun f => ?_⟩
  filter_upwards [operatorFieldOnL2_ae (timeMeasure T) (hm.toLp P) f, hm.coeFn_toLp] with t ht hpt
  exact ht.trans (congrArg (fun L : G →L[ℝ] H => L (f t)) hpt)

end ChaplyginBlowup.TimeSobolev
