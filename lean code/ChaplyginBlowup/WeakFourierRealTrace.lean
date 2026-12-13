import ChaplyginBlowup.WeakFourierTrace
import ChaplyginBlowup.WeakFourierTimeL2

/-! Apply the physical Fourier norm to real scalar and vector
components of the same space-time weak derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.Sobolev

open TimeSobolev Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 3500000 in
theorem exists_weightedTransform_trace_of_real_component {T M : ℝ} (hM : 0 ≤ M) (m : ℕ)
    (P : K →L[ℝ] ℝ) (U : List Space → Trace T (HilbertSpatialL2 K))
    (hU : ∀ t : Icc (0:ℝ) T, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hb : ∀ k ≤ m, ∀ (I : Fin k → Fin 3) (t : Icc (0:ℝ) T),
      ‖U (List.ofFn (fun j => axis (I j))) t‖ ≤ M) :
    let A := (Complex.ofRealCLM.comp P).compLpL 2 (volume : Measure Space)
    ∃ G : Trace T SpatialL2, ‖G‖ ≤ (2:ℝ)^m*(‖A‖*M) ∧
      ∀ t : Icc (0:ℝ) T, IsWeightedTransform m (A (U [] t)) (G t) := by
  intro A
  let V (l : List Space) := A.compLeftContinuous ℝ (Icc (0:ℝ) T) (U l)
  have hV (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (fun l => V l t) :=
    fun l e hl => (hU t l e hl).compLpL (Complex.ofRealCLM.comp P)
  have hBd (k : ℕ) (hk : k ≤ m) (I : Fin k → Fin 3) (t : Icc (0:ℝ) T) :
      ‖V (List.ofFn (fun j => axis (I j))) t‖ ≤ ‖A‖*M :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb k hk I t) (norm_nonneg A))
  exact exists_weightedTransform_trace_norm_le_of_weakWords (mul_nonneg (norm_nonneg A) hM) m V hV hBd

set_option maxHeartbeats 4200000 in
theorem exists_weightedTransform_timeL2_of_real_component {T : ℝ} (m : ℕ)
    (P : K →L[ℝ] ℝ) (U : List Space → TimeL2 T (HilbertSpatialL2 K))
    (hU : HasTimeL2SpatialWeakDerivativesTo m U) :
    let A := (Complex.ofRealCLM.comp P).compLpL 2 (volume : Measure Space)
    let V (l : List Space) := A.compLpL 2 (timeMeasure T) (U l)
    ∃ G : TimeL2 T SpatialL2,
      (∀ᵐ t ∂timeMeasure T, IsWeightedTransform m (A (U [] t)) (G t)) ∧
      ‖G‖^2 = ∑ k ∈ Finset.range (m+1), (m.choose k:ℝ)*
        ∑ I : Fin k → Fin 3, ‖V (List.ofFn (fun j => axis (I j)))‖^2 := by
  intro A V
  have hV : HasTimeL2SpatialWeakDerivativesTo m V :=
    hU.map A (fun _ _ _ h => h.compLpL (Complex.ofRealCLM.comp P))
  obtain ⟨G,hG,hNorm⟩ := exists_weightedTransform_timeL2_of_weakCoordinateJets m V hV
  refine ⟨G,?_,hNorm⟩
  filter_upwards [hG,A.coeFn_compLpL (U [])] with t ht ha
  have hx : V [] t = A (U [] t) := ha
  rwa [hx] at ht

end ChaplyginBlowup.Sobolev
