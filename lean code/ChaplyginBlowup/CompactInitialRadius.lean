import ChaplyginBlowup.CompactDataCutoffJets

/-! Choose one exterior and reference cutoff radius for all the finite
derivative orders required by the local existence and finite speed estimates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal
namespace ChaplyginBlowup.Gluing

/-- The two reference errors and the two exterior perturbations at one derivative order. -/
def CutoffJetBounds (d : Data) (R : ℝ) (j : ℕ) (δ : ℝ≥0∞) : Prop :=
  eLpNorm (fun x => iteratedFDeriv ℝ j (compactReferenceData R d).v x-iteratedFDeriv ℝ j d.v x)
    2 (volume : Measure Space) < δ ∧
  eLpNorm (fun x => iteratedFDeriv ℝ j (fun y => (compactReferenceData R d).ρ y-1) x-
    iteratedFDeriv ℝ j (fun y => d.ρ y-1) x) 2 (volume : Measure Space) < δ ∧
  eLpNorm (iteratedFDeriv ℝ j (compactExteriorData R d).v) 2 (volume : Measure Space) < δ ∧
  eLpNorm (iteratedFDeriv ℝ j (fun x => (compactExteriorData R d).ρ x-1)) 2 (volume : Measure Space) < δ

/-- Every sufficiently large radius along the cutoff sequence satisfies the strict finite-propagation margin and
simultaneously controls every reference and exterior error through order `m`. -/
theorem eventually_large_compact_initial_radius (T : ℝ) (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hv₂ : ∀ m, MemLp (iteratedFDeriv ℝ m d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ m, MemLp (iteratedFDeriv ℝ m (fun x => d.ρ x-1)) 2 (volume : Measure Space))
    (m : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, let R := 8*((k:ℝ)+1)
                      8*(1+3*T) < R ∧ ∀ j ≤ m, CutoffJetBounds d R j δ := by
  let R (k : ℕ) := 8*((k:ℝ)+1)
  have hEach (j : ℕ) : ∀ᶠ k in atTop, CutoffJetBounds d (R k) j δ := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := compact_initialData_cutoff_jets_tendsto d hv hρ hv₂ hρ₂ j
    exact (h₁.eventually (Iio_mem_nhds hδ)).and ((h₂.eventually (Iio_mem_nhds hδ)).and
      ((h₃.eventually (Iio_mem_nhds hδ)).and (h₄.eventually (Iio_mem_nhds hδ))))
  obtain ⟨N,hN⟩ := exists_nat_ge (3*T)
  have hLarge : ∀ᶠ k : ℕ in atTop, 8*(1+3*T) < R k := by
    filter_upwards [eventually_gt_atTop N] with k hk
    have hNk : (N:ℝ) < (k:ℝ) := Nat.cast_lt.mpr hk
    dsimp only [R]
    linarith
  filter_upwards [hLarge,(eventually_all_finset (Finset.range (m+1))).2 (fun j _ => hEach j)] with k hk hAll
  exact ⟨hk,fun j hj => hAll j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩

/-- A single radius satisfies the strict finite-propagation margin and
simultaneously controls every reference and exterior error through order `m`. -/
theorem exists_large_compact_initial_radius (T : ℝ) (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hv₂ : ∀ m, MemLp (iteratedFDeriv ℝ m d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ m, MemLp (iteratedFDeriv ℝ m (fun x => d.ρ x-1)) 2 (volume : Measure Space))
    (m : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ R : ℝ, 8*(1+3*T) < R ∧ ∀ j ≤ m, CutoffJetBounds d R j δ := by
  obtain ⟨k,hR,hJ⟩ := (eventually_large_compact_initial_radius T d hv hρ hv₂ hρ₂ m hδ).exists
  exact ⟨8*((k:ℝ)+1),hR,hJ⟩

end ChaplyginBlowup.Gluing
