import ChaplyginBlowup.AcousticFamilyNorm
import ChaplyginBlowup.AcousticSources

/-! Combine the derivatives in a finite family in ℓ². For annular estimates, take the product of counting measure and the time measure.
For the ordinary source norm and the supremum in time, combine the components at each time first. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A X E : Type*} [Fintype A] [NormedAddCommGroup E]

/-- Pointwise Euclidean aggregation of the norms of a finite family. -/
def componentNorm (u : A → X → E) (x : X) : ℝ :=
  Real.sqrt (∑ a, ‖u a x‖^2)

theorem componentNorm_nonneg (u : A → X → E) (x : X) : 0 ≤ componentNorm u x :=
  Real.sqrt_nonneg _

variable [MeasurableSpace X]

theorem componentNorm_meas {μ : Measure X} {u : A → X → E}
    (h : ∀ a, AEStronglyMeasurable (u a) μ) : AEStronglyMeasurable (componentNorm u) μ :=
  ((Finset.aemeasurable_fun_sum Finset.univ
    (fun a _ => (h a).norm.aemeasurable.pow_const 2)).sqrt).aestronglyMeasurable

theorem componentNorm_l2_sq (μ : Measure X) (u : A → X → E)
    (h : ∀ a, AEStronglyMeasurable (u a) μ) :
    (eLpNorm (componentNorm u) 2 μ)^2 = ∑ a, (eLpNorm (u a) 2 μ)^2 := by
  unfold componentNorm
  simpa only [eLpNorm_norm] using
    eLpNorm_sq_sum_components μ Finset.univ (fun a x => ‖u a x‖) (fun a _ => (h a).norm)

/-- A componentwise L² bound with a single constant gives the very same bound
after taking the square sum. -/
theorem componentNorm_l2_le {F : Type*} [NormedAddCommGroup F] {μ : Measure X}
    {u : A → X → E} {v : A → X → F} (hu : ∀ a, AEStronglyMeasurable (u a) μ)
    (hv : ∀ a, AEStronglyMeasurable (v a) μ) {K : ℝ≥0∞}
    (h : ∀ a, eLpNorm (u a) 2 μ ≤ K * eLpNorm (v a) 2 μ) :
    eLpNorm (componentNorm u) 2 μ ≤ K * eLpNorm (componentNorm v) 2 μ := by
  apply (ENNReal.pow_le_pow_left_iff (n := 2) (by decide)).mp
  rw [mul_pow, componentNorm_l2_sq μ u hu, componentNorm_l2_sq μ v hv, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => (ENNReal.pow_le_pow_left (h a)).trans_eq (mul_pow ..)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype A] [MeasurableSingletonClass A] in
private theorem count_prod_eq_sum (μ : Measure X) [SFinite μ] :
    (Measure.count : Measure A).prod μ = Measure.sum (fun a : A => μ.map (Prod.mk a)) := by
  rw [Measure.count, Measure.prod_sum_left]
  congr 1
  funext a
  exact Measure.dirac_prod a

/-- Almost-everywhere statements for the counting product are exactly the
almost-everywhere statements for each member of the family. -/
theorem ae_count_prod_iff (μ : Measure X) [SFinite μ] {P : A × X → Prop} :
    (∀ᵐ z ∂(Measure.count : Measure A).prod μ, P z) ↔ ∀ a, ∀ᵐ x ∂μ, P (a,x) := by
  rw [count_prod_eq_sum, Measure.ae_sum_iff]
  exact forall_congr' fun a => (measurableEmbedding_prodMk_left a).ae_map_iff

theorem aestronglyMeasurable_count_prod_iff (μ : Measure X) [SFinite μ] {v : A × X → E} :
    AEStronglyMeasurable v ((Measure.count : Measure A).prod μ) ↔
      ∀ a, AEStronglyMeasurable (fun x => v (a,x)) μ := by
  rw [count_prod_eq_sum, aestronglyMeasurable_sum_measure_iff]
  exact forall_congr' fun a => (measurableEmbedding_prodMk_left a).aestronglyMeasurable_map_iff

theorem lintegral_count_prod (μ : Measure X) [SFinite μ] (v : A × X → ℝ≥0∞) :
    (∫⁻ z, v z ∂(Measure.count : Measure A).prod μ) = ∑ a, ∫⁻ x, v (a,x) ∂μ := by
  rw [count_prod_eq_sum, lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => (measurableEmbedding_prodMk_left a).lintegral_map _

variable {ι : Type*} [MeasurableSpace ι]

/-- Regard a finite family of spacetime fields as a field on the product of
the index set and the time space, with counting measure in the index. -/
def countedField (u : A → ι × Space → E) (z : (A × ι) × Space) : E :=
  u z.1.1 (z.1.2,z.2)

theorem countedField_meas {F : Type*} [MeasurableSpace F] {u : A → ι × Space → F}
    (h : ∀ a, Measurable (u a)) : Measurable (countedField u) :=
  (measurable_from_prod_countable_right (f := Function.uncurry u) h).comp
    MeasurableEquiv.prodAssoc.measurable

theorem aestronglyMeasurable_countedField_iff (τ : Measure ι) [SFinite τ] (ν : Measure Space)
    [SFinite ν] {u : A → ι × Space → E} :
    AEStronglyMeasurable (countedField u) (((Measure.count : Measure A).prod τ).prod ν) ↔
      ∀ a, AEStronglyMeasurable (u a) (τ.prod ν) := by
  let e : ((A × ι) × Space) ≃ᵐ (A × (ι × Space)) := MeasurableEquiv.prodAssoc
  have h := measurePreserving_prodAssoc (Measure.count : Measure A) τ ν
  change AEStronglyMeasurable ((Function.uncurry u) ∘ e) _ ↔ _
  rw [← e.measurableEmbedding.aestronglyMeasurable_map_iff, h.map_eq]
  exact aestronglyMeasurable_count_prod_iff (τ.prod ν)

theorem lintegral_countedField (τ : Measure ι) [SFinite τ] (ν : Measure Space) [SFinite ν]
    (u : A → ι × Space → ℝ≥0∞) :
    (∫⁻ z, countedField u z ∂((Measure.count : Measure A).prod τ).prod ν) =
      ∑ a, ∫⁻ z, u a z ∂τ.prod ν := by
  have h := measurePreserving_prodAssoc (Measure.count : Measure A) τ ν
  exact (h.lintegral_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding (Function.uncurry u)).trans
    (lintegral_count_prod (τ.prod ν) (Function.uncurry u))

theorem countedField_l2 (τ : Measure ι) [SFinite τ] (ν : Measure Space) [SFinite ν]
    (u : A → ι × Space → E) (hu : ∀ a, AEStronglyMeasurable (u a) (τ.prod ν)) :
    eLpNorm (countedField u) 2 (((Measure.count : Measure A).prod τ).prod ν) =
      eLpNorm (componentNorm u) 2 (τ.prod ν) := by
  apply (ENNReal.pow_right_strictMono (n := 2) (by decide)).injective
  change (eLpNorm (countedField u) 2 (((Measure.count : Measure A).prod τ).prod ν))^2 =
    (eLpNorm (componentNorm u) 2 (τ.prod ν))^2
  rw [componentNorm_l2_sq _ _ hu]
  simp_rw [l2_square_integral]
  exact lintegral_countedField τ ν (fun a z => ‖u a z‖ₑ^2)

private theorem prod_restrict_space (τ : Measure ι) [SFinite τ] (j : ℤ) :
    (τ.prod volume).restrict (cylinder j) =
      τ.prod ((volume : Measure Space).restrict (shell j)) := by
  rw [show cylinder j = (univ : Set ι) ×ˢ shell j by ext z; simp [cylinder],
    ← Measure.prod_restrict, Measure.restrict_univ]

theorem countedField_shellL2 (τ : Measure ι) [SFinite τ] (u : A → ι × Space → E)
    (hu : ∀ a, AEStronglyMeasurable (u a) (τ.prod volume)) (j : ℤ) :
    shellL2 ((Measure.count : Measure A).prod τ) (countedField u) j =
      shellL2 τ (componentNorm u) j := by
  rw [shellL2, shellL2, prod_restrict_space, prod_restrict_space]
  exact countedField_l2 τ _ u fun a => (prod_restrict_space τ j) ▸ (hu a).restrict

theorem countedField_localEnergy (τ : Measure ι) [SFinite τ] (u : A → ι × Space → E)
    (hu : ∀ a, AEStronglyMeasurable (u a) (τ.prod volume)) :
    localEnergy ((Measure.count : Measure A).prod τ) (countedField u) =
      localEnergy τ (componentNorm u) := by
  simp only [localEnergy, countedField_shellL2 τ u hu]

theorem countedField_sourceNorm (τ : Measure ι) [SFinite τ] (u : A → ι × Space → E)
    (hu : ∀ a, AEStronglyMeasurable (u a) (τ.prod volume)) :
    sourceNorm ((Measure.count : Measure A).prod τ) (countedField u) =
      sourceNorm τ (componentNorm u) := by
  simp only [sourceNorm, countedField_shellL2 τ u hu]

namespace Variables

def counted (U : A → Variables ι) : Variables (A × ι) :=
  ⟨countedField (fun a => (U a).p), countedField (fun a => (U a).q),
    countedField (fun a => (U a).potential)⟩

variable {τ : Measure ι} {U : A → Variables ι}

theorem Sobolev.counted [SFinite τ] (h : ∀ a, (U a).Sobolev τ) :
    (counted U).Sobolev ((Measure.count : Measure A).prod τ) where
  p_meas := (aestronglyMeasurable_countedField_iff τ volume).2 fun a => (h a).p_meas
  q_meas := (aestronglyMeasurable_countedField_iff τ volume).2 fun a => (h a).q_meas
  potential_meas := (aestronglyMeasurable_countedField_iff τ volume).2 fun a => (h a).potential_meas
  slices := (ae_count_prod_iff τ).2 fun a => (h a).slices

/-- The annular Hardy bound for the actual family of Sobolev potentials.
The constant is uniform in the number of commuted equations. -/
theorem Sobolev.family_weighted_bound [SFinite τ] (h : ∀ a, (U a).Sobolev τ) :
    sourceNorm τ (componentNorm fun a => (U a).size) ≤
      9 * sourceNorm τ (componentNorm fun a => (U a).kinetic) := by
  have hc := (Sobolev.counted h).weighted_bound
  change sourceNorm _ (countedField fun a => (U a).size) ≤
    9 * sourceNorm _ (countedField fun a => (U a).kinetic) at hc
  rwa [countedField_sourceNorm τ _ (fun a => (h a).size_meas),
    countedField_sourceNorm τ _ (fun a => (h a).kinetic_meas)] at hc

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Sobolev.family_slice_bound (h : ∀ a, (U a).Sobolev τ) :
    ∀ᵐ t ∂τ, eLpNorm (fun x => componentNorm (fun a => (U a).size) (t,x)) 2 volume ≤
      3 * eLpNorm (fun x => componentNorm (fun a => (U a).kinetic) (t,x)) 2 volume := by
  filter_upwards [ae_all_iff.2 (fun a => (h a).size_meas.prodMk_left),
    ae_all_iff.2 (fun a => (h a).kinetic_meas.prodMk_left),
    ae_all_iff.2 (fun a => (h a).slice_bound)] with t hs hk hle
  exact componentNorm_l2_le hs hk hle

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Sobolev.family_ordinary_bound (h : ∀ a, (U a).Sobolev τ) :
    ordinaryNorm τ (componentNorm fun a => (U a).size) ≤
      3 * ordinaryNorm τ (componentNorm fun a => (U a).kinetic) := by
  rw [ordinaryNorm, ordinaryNorm, ← lintegral_const_mul' _ _ (by norm_num : (3:ℝ≥0∞) ≠ ∞)]
  exact lintegral_mono_ae (Sobolev.family_slice_bound h)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Sobolev.family_peak_bound (h : ∀ a, (U a).Sobolev τ) :
    peakNorm τ (componentNorm fun a => (U a).size) ≤
      3 * peakNorm τ (componentNorm fun a => (U a).kinetic) := by
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [Sobolev.family_slice_bound h,
    ENNReal.ae_le_essSup (μ := τ) (fun t =>
      eLpNorm (fun x => componentNorm (fun a => (U a).kinetic) (t,x)) 2 volume)] with t ht hp
  exact ht.trans (mul_le_mul_right hp 3)

end Variables
end ChaplyginBlowup.Acoustic
