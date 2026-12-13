import ChaplyginBlowup.TestSobolev

/-! Approximate the gradient in L²(ρ dx) by gradients of test functions to obtain a potential in L⁶(dx). -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace ChaplyginBlowup.Helmholtz

variable (μ : Measure Space) [IsLocallyFiniteMeasure μ]

/-- The closure in L⁶(dx) × L²(μ) of the pairs consisting of a test function and its gradient. -/
def homogeneousSpace : Submodule ℝ (Potential × Fields μ) :=
  (testValue.prod (testGradient μ)).range.topologicalClosure

instance : CompleteSpace (homogeneousSpace μ) := by
  unfold homogeneousSpace
  infer_instance

/-- The three-dimensional Sobolev inequality extends to the closure of the test function pairs. -/
theorem potential_estimate (k : ℝ≥0) (hk : (volume : Measure Space) ≤ (k : ℝ≥0∞) • μ) :
    ∃ C : ℝ≥0, ∀ p ∈ homogeneousSpace μ, ‖p.1‖ ≤ C * ‖p.2‖ := by
  obtain ⟨C,hC⟩ := test_sobolev_bound μ k hk
  refine ⟨C, ?_⟩
  have hcl : IsClosed {p : Potential × Fields μ | ‖p.1‖ ≤ C * ‖p.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  have hsub : ((testValue.prod (testGradient μ)).range : Set (Potential × Fields μ)) ⊆
      {p | ‖p.1‖ ≤ C * ‖p.2‖} := by
    rintro _ ⟨f,rfl⟩
    exact hC f
  exact fun p hp => closure_minimal hsub hcl hp

theorem unique_potential (k : ℝ≥0) (hk : (volume : Measure Space) ≤ (k : ℝ≥0∞) • μ)
    {G : Fields μ} (hG : G ∈ gradientSpace μ) :
    ∃! u : Potential, (u,G) ∈ homogeneousSpace μ := by
  obtain ⟨C,hC⟩ := potential_estimate μ k hk
  let D : homogeneousSpace μ →L[ℝ] Fields μ :=
    (ContinuousLinearMap.snd ℝ Potential (Fields μ)).comp (homogeneousSpace μ).subtypeL
  have hD : AntilipschitzWith (max C 1) D := by
    apply D.antilipschitz_of_bound
    intro p
    change max ‖p.val.1‖ ‖p.val.2‖ ≤ (max C 1 : ℝ≥0) * ‖p.val.2‖
    apply max_le
    · exact (hC p p.property).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C 1) (norm_nonneg _))
    · exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast le_max_right C 1)
  have hrange : gradientSpace μ ≤ D.toLinearMap.range := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rw [testGradients_eq_range μ]
      rintro _ ⟨φ,rfl⟩
      let p := (testValue φ, testGradient μ φ)
      have hp : p ∈ homogeneousSpace μ := (testValue.prod (testGradient μ)).range.le_topologicalClosure ⟨φ,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
    · exact hD.isClosed_range D.uniformContinuous
  obtain ⟨p,hp⟩ := hrange hG
  change p.val.2 = G at hp
  refine ⟨p.val.1, ?_, ?_⟩
  · simpa only [← hp, Prod.mk.eta] using p.property
  · intro u hu
    let q : homogeneousSpace μ := ⟨(u,G), hu⟩
    have he : q = p := hD.injective (show D q = D p from hp.symm)
    exact congrArg (fun y : homogeneousSpace μ => y.val.1) he

/-- For continuous densities bounded away from zero, the mass projection has a unique L⁶ potential satisfying the weak divergence equation. -/
theorem mass_potential {ρ : Space → ℝ} (hc : Continuous ρ) {m : ℝ} (hm : 0 < m)
    (hb : ∀ x, m ≤ ρ x) (H : Fields (massMeasure ρ)) :
    letI : IsLocallyFiniteMeasure (massMeasure ρ) := IsLocallyFiniteMeasure.withDensity_ofReal hc
    (∃! u : Potential, (u, projection (massMeasure ρ) H) ∈ homogeneousSpace (massMeasure ρ)) ∧
    (∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, inner ℝ (H x - (projection (massMeasure ρ) H) x) (gradient φ x) ∂(massMeasure ρ) = 0) := by
  let : IsLocallyFiniteMeasure (massMeasure ρ) := IsLocallyFiniteMeasure.withDensity_ofReal hc
  obtain ⟨k,hk⟩ := volume_le_massMeasure hm hb
  exact ⟨unique_potential _ k hk (projection_mem H), fun _ hs hφ => weak_divergence hc H hs hφ⟩

end ChaplyginBlowup.Helmholtz
