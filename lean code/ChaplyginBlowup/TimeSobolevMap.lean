import ChaplyginBlowup.TimeSobolevSpace

/-! A fixed spatial operator commutes with the time derivative in the Sobolev space.
Using one fixed spatial weight preserves the constant in the two-endpoint estimate for the time-dependent mass norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Distributions

namespace ChaplyginBlowup.TimeSobolev

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

def mapGraph (T : ℝ) (A : E →L[ℝ] F) : Graph T E →L[ℝ] Graph T F :=
  let L := A.compLpL 2 (timeMeasure T)
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ (TimeL2 T F) (TimeL2 T F)
  P.symm.toContinuousLinearMap.comp
    ((L.comp (WithLp.fstL 2 ℝ (TimeL2 T E) (TimeL2 T E))).prod
      (L.comp (WithLp.sndL 2 ℝ (TimeL2 T E) (TimeL2 T E))))

@[simp] theorem mapGraph_fst (T : ℝ) (A : E →L[ℝ] F) (w : Graph T E) :
    (mapGraph T A w).fst = A.compLpL 2 (timeMeasure T) w.fst := rfl

@[simp] theorem mapGraph_snd (T : ℝ) (A : E →L[ℝ] F) (w : Graph T E) :
    (mapGraph T A w).snd = A.compLpL 2 (timeMeasure T) w.snd := rfl

theorem mapGraph_test (T : ℝ) (A : E →L[ℝ] F) (f : 𝓓(timeInterior T, E)) :
    mapGraph T A (testGraph T f) = testGraph T (TestFunction.postcompCLM A f) := by
  let g := TestFunction.postcompCLM A f
  have hg (t : ℝ) : g t = A (f t) := rfl
  have hd (t : ℝ) : deriv (g : ℝ → F) t = A (deriv (f : ℝ → E) t) := by
    have hf := smoothPaths_differentiable (testPath T f) t
    have h := A.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
    exact h.deriv
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (mapGraph T A (testGraph T f)).fst = (testGraph T g).fst
    rw [mapGraph_fst]
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (p := 2) (testGraph T f).fst,
      smoothGraph_fst_ae T (testPath T f), smoothGraph_fst_ae T (testPath T g)] with t ha hf hg'
    exact ha.trans ((congrArg A hf).trans ((hg t).symm.trans hg'.symm))
  · change (mapGraph T A (testGraph T f)).snd = (testGraph T g).snd
    rw [mapGraph_snd]
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (p := 2) (testGraph T f).snd,
      smoothGraph_snd_ae T (testPath T f), smoothGraph_snd_ae T (testPath T g)] with t ha hf hg'
    exact ha.trans ((congrArg A hf).trans ((hd t).symm.trans hg'.symm))

/-- Applying the same fixed spatial operator to the function and derivative
preserves the actual two-zero-endpoint Sobolev condition. -/
theorem mapGraph_mem_H10 (T : ℝ) (A : E →L[ℝ] F) {w : Graph T E} (hw : w ∈ H10 T) :
    mapGraph T A w ∈ H10 T := by
  have hc : IsClosed (H10 (E := F) T : Set (Graph T F)) :=
    (testGraph (E := F) T).range.isClosed_topologicalClosure
  have hin : ((testGraph (E := E) T).range : Set (Graph T E)) ⊆
      mapGraph T A ⁻¹' (H10 (E := F) T : Set (Graph T F)) := by
    rintro _ ⟨f,rfl⟩
    change mapGraph T A (testGraph T f) ∈ H10 T
    rw [mapGraph_test]
    exact (testGraph (E := F) T).range.le_topologicalClosure ⟨_,rfl⟩
  exact closure_minimal hin (hc.preimage (mapGraph T A).continuous) hw

end ChaplyginBlowup.TimeSobolev

namespace ChaplyginBlowup.TimeSobolev

variable {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Transfer the sharp inequality through the same (L²) mass factor on both
coordinates, with a time-independent spatial comparison on the two sides. -/
theorem H10_mass_poincare {T : ℝ} (hT : 0 < T) (A : E →L[ℝ] F)
    (M : TimeL2 T E →L[ℝ] Y) {r : ℝ} (hr : 0 ≤ r)
    (hlo : ∀ u, ‖A.compLpL 2 (timeMeasure T) u‖ ≤ ‖M u‖)
    (hhi : ∀ u, ‖M u‖ ≤ r*‖A.compLpL 2 (timeMeasure T) u‖)
    {w : Graph T E} (hw : w ∈ H10 T) :
    ‖M w.fst‖ ≤ ((T/Real.pi)*r)*‖M w.snd‖ := by
  have hp := H10_poincare hT (mapGraph_mem_H10 T A hw)
  rw [mapGraph_fst,mapGraph_snd] at hp
  have hTπ : 0 ≤ T/Real.pi := div_nonneg hT.le Real.pi_pos.le
  calc
    _ ≤ r*‖A.compLpL 2 (timeMeasure T) w.fst‖ := hhi _
    _ ≤ r*((T/Real.pi)*‖A.compLpL 2 (timeMeasure T) w.snd‖) := mul_le_mul_of_nonneg_left hp hr
    _ ≤ r*((T/Real.pi)*‖M w.snd‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlo _) hTπ) hr
    _ = _ := by ring

end ChaplyginBlowup.TimeSobolev
