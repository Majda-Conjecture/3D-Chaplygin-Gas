import ChaplyginBlowup.WeakFourierRealTrace
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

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

end ChaplyginBlowup.Acoustic
