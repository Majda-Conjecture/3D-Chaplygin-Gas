import ChaplyginBlowup.OuterUniformTailBudget
import ChaplyginBlowup.OuterReferenceSoundLimit
import ChaplyginBlowup.WeakFourierRealTrace

/-! Ordinary Sobolev norms of the actual initial velocity and sound increments.
The comparison keeps the coefficient one in the sum at the seed order. -/

noncomputable section
open Filter Set MeasureTheory Finset
open scoped Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem realComplexL2_norm (u : HilbertSpatialL2 ℝ) :
    ‖Complex.ofRealCLM.compLpL 2 (volume : Measure Space) u‖ = ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) u] with x hx
  rw [hx]
  exact Complex.norm_real _

/-- The scalar initial Fourier representative has exactly the real weak-jet norm. -/
theorem exists_scalarFourier_of_spatial_trace {T : ℝ} (m : ℕ)
    (U : List Space → Trace T (HilbertSpatialL2 ℝ)) (t : Icc (0:ℝ) T)
    (hU : HasSpatialWeakDerivativesTo m (fun w => U w t)) :
    let A := Complex.ofRealCLM.compLpL 2 (volume : Measure Space)
    ∃ G : Sobolev.SpatialL2, Sobolev.IsWeightedTransform m (A (U [] t)) G ∧
      spatialSobolevTraceSize U m t = ‖G‖ := by
  intro A
  let V (l : List Space) := A (U l t)
  have hV : HasSpatialWeakDerivativesTo m V := fun l e hl => (hU l e hl).compLpL Complex.ofRealCLM
  obtain ⟨G,hG,hNorm⟩ := Sobolev.exists_weightedTransform_of_weakCoordinateJets m V hV
  refine ⟨G,hG,?_⟩
  rw [← Real.sqrt_sq (norm_nonneg G)]
  apply congrArg Real.sqrt
  rw [hNorm]
  change (∑ k ∈ range (m+1), (m.choose k:ℝ)*∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis) t‖^2) = _
  simp only [List.map_ofFn,Function.comp_def,V,A,realComplexL2_norm]

/-- At a fixed time lowering the Sobolev order decreases the physical trace norm. -/
theorem spatialSobolevTraceSize_apply_mono {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : List Space → Trace T (HilbertSpatialL2 E))
    (t : Icc (0:ℝ) T) {a b : ℕ} (hab : a ≤ b) :
    spatialSobolevTraceSize U a t ≤ spatialSobolevTraceSize U b t := by
  let W (k : ℕ) := ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis) t‖^2
  have hW (k : ℕ) : 0 ≤ W k := sum_nonneg fun _ _ => sq_nonneg _
  change Real.sqrt (∑ k ∈ range (a+1), (a.choose k:ℝ)*W k) ≤ Real.sqrt (∑ k ∈ range (b+1), (b.choose k:ℝ)*W k)
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ k ∈ range (a+1), (b.choose k:ℝ)*W k := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hab) (hW k)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hab))
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hW k))

/-- At time zero, all actual updates together spend at most one Mach-square.
The physical step hypothesis is the two-component norm on each old interval,
with the order allowed to increase from the seed order. -/
theorem eventually_oldWindow_initial_sobolev_sum (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (q : ℕ → ℕ), Monotone q →
      ∀ (V : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
        (C : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ)),
      (∀ n, ‖spatialSobolevTraceSize (V n) (q n)+spatialSobolevTraceSize (C n) (q n)‖ ≤
        (outerLayerFrequency (x^(1/4:ℝ)) n)⁻¹) →
      let cost (n : ℕ) := spatialSobolevTraceSize (V n) (q 0) (leftEndpoint (hτ n))+
        spatialSobolevTraceSize (C n) (q 0) (leftEndpoint (hτ n))
      Summable cost ∧ (∑' n, cost n) ≤ (x^(-D))^2 := by
  filter_upwards [eventually_outerLayerFrequency_initial_budget D zero_lt_one] with x hx
  intro τ hτ q hq V C hStep cost
  have hPos (n : ℕ) : 0 ≤ cost n := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hLe (n : ℕ) : cost n ≤ (outerLayerFrequency (x^(1/4:ℝ)) n)⁻¹ := by
    let t := leftEndpoint (hτ n)
    let F := spatialSobolevTraceSize (V n) (q n)+spatialSobolevTraceSize (C n) (q n)
    calc
      _ ≤ F t := add_le_add (spatialSobolevTraceSize_apply_mono _ t (hq (Nat.zero_le n)))
        (spatialSobolevTraceSize_apply_mono _ t (hq (Nat.zero_le n)))
      _ ≤ ‖F‖ := (Real.le_norm_self _).trans (F.norm_coe_le_norm t)
      _ ≤ _ := hStep n
  have hSum := hx.1.of_nonneg_of_le hPos hLe
  exact ⟨hSum,(hSum.tsum_le_tsum hLe hx.1).trans (by simpa only [one_mul] using hx.2.le)⟩

/-- Fourier form of the manuscript's initial normal-data sum. All four
transforms read the actual adjacent physical data at the left endpoint.
The sum uses the ordinary vector norm and scalar norm separately. -/
theorem eventually_initial_fourier_increments_of_old_windows (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (q : ℕ → ℕ), Monotone q →
      ∀ (v : ℕ → Space → Space) (c : ℕ → Space → ℝ)
        (V : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
        (C : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ)),
      (∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => V n l t)) →
      (∀ n, HasSpatialWeakDerivativesTo (q n) (fun l => C n l (leftEndpoint (hτ n)))) →
      (∀ n, (V n [] (leftEndpoint (hτ n)) : Space → Space) =ᵐ[volume] fun y => v (n+1) y-v n y) →
      (∀ n, (C n [] (leftEndpoint (hτ n)) : Space → ℝ) =ᵐ[volume] fun y => c (n+1) y-c n y) →
      (∀ n, ‖spatialSobolevTraceSize (V n) (q n)+spatialSobolevTraceSize (C n) (q n)‖ ≤
        (outerLayerFrequency (x^(1/4:ℝ)) n)⁻¹) →
      ∃ (U G : ℕ → Fin 3 → Sobolev.SpatialL2) (p g : ℕ → Sobolev.SpatialL2),
        (∀ n i, (U n i : Space → ℂ) =ᵐ[volume] fun y => (((v (n+1) y-v n y) i : ℝ) : ℂ)) ∧
        (∀ n i, Sobolev.IsWeightedTransform (q 0) (U n i) (G n i)) ∧
        (∀ n, (p n : Space → ℂ) =ᵐ[volume] fun y => ((c (n+1) y-c n y : ℝ) : ℂ)) ∧
        (∀ n, Sobolev.IsWeightedTransform (q 0) (p n) (g n)) ∧
        Summable (fun n => Real.sqrt (∑ i, ‖G n i‖^2)+‖g n‖) ∧
        (∑' n, (Real.sqrt (∑ i, ‖G n i‖^2)+‖g n‖)) ≤ (x^(-D))^2 := by
  filter_upwards [eventually_oldWindow_initial_sobolev_sum D] with x hResult
  intro τ hτ q hq v c V C hV hC hV₀ hC₀ hStep
  let t (n : ℕ) := leftEndpoint (hτ n)
  let P (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let U (n : ℕ) (i : Fin 3) := (P i).compLpL 2 (volume : Measure Space) (V n [] (t n))
  let p (n : ℕ) := Complex.ofRealCLM.compLpL 2 (volume : Measure Space) (C n [] (t n))
  choose G hG hGN using fun n => exists_spatialSobolevTraceSize_fourier (q 0) (V n)
    (fun t l e hl => hV n t l e (hl.trans_le (hq (Nat.zero_le n))))
  choose g hg hgN using fun n => exists_scalarFourier_of_spatial_trace (q 0) (C n) (t n)
    (fun l e hl => hC n l e (hl.trans_le (hq (Nat.zero_le n))))
  refine ⟨U,fun n i => G n i (t n),p,g,?_,fun n i => hG n i (t n),?_,hg,?_⟩
  · intro n i
    filter_upwards [(P i).coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (V n [] (t n)),hV₀ n] with y hP hVy
    change (P i).compLpL 2 (volume : Measure Space) (V n [] (t n)) y = _
    rw [hP,hVy]
    rfl
  · intro n
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (C n [] (t n)),hC₀ n] with y hP hCy
    change Complex.ofRealCLM.compLpL 2 (volume : Measure Space) (C n [] (t n)) y = _
    rw [hP,hCy]
    rfl
  · simpa only [t,← hGN,← hgN] using hResult τ hτ q hq V C hStep

end ChaplyginBlowup.Acoustic
