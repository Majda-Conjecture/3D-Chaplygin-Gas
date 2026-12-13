import ChaplyginBlowup.TransverseCompactParameterSlices
import ChaplyginBlowup.FiniteL2ParameterTraceContinuity
import ChaplyginBlowup.FiniteL2FrozenTraceContinuity
import ChaplyginBlowup.TransverseMeasuredTraceForcing

/-! The measured positive-order commutator uses exactly the data and the
lower-order solution traces in the joint slab estimate. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.TimeSobolev

variable {V D E ι : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [Fintype ι]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E]

set_option maxHeartbeats 8200000 in
theorem normalized_frozen_jet_slice_leibniz {ν : Measure V} [IsFiniteMeasure ν] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {T : ℝ} (t : Icc (0:ℝ) T) (q : Trace T ℝ) (hq : ∀ r, 0 < q r)
    {O L : Set D} (hO : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O)
    (label : V → D) (hLabel : Continuous label) (hLabelL : ∀ z, label z ∈ L)
    (d : ι → D) (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O)
    (m : ℕ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hCoeff : ∀ j, 0 < j → j ≤ m → ∀ z, ‖orderedWordJet d (fun y => A y t) (label z) j‖ ≤ b j) :
    let jet (u : D → Trace T E) (k : ℕ) (x : D) := finiteL2Trace
      (fun w : Fin k → ι => iteratedFDerivWithin ℝ k u O x (d ∘ w))
    let R (x y : D) := traceClmApply T (A y-A x) (W y)+g y
    let F (z : V) := (q t)⁻¹ • jet (R (label z)) m (label z) t
    let G (z : V) := (q t)⁻¹ • jet g m (label z) t
    let U (k : ℕ) (z : V) := (q t)⁻¹ • jet W k (label z) t
    MemLp F p ν ∧ lpNorm F p ν ≤ lpNorm G p ν + ∑ j ∈ range m,
      ((m.choose (j+1):ℝ)*b (j+1))*lpNorm (U (m-(j+1))) p ν := by
  intro jet R F G U
  have hLabelO (z : V) : label z ∈ O := hLO (hLabelL z)
  have hRJet : ContinuousOn (fun x => jet (R x) m x) O :=
    continuousOn_finiteL2Trace_frozen_forcing hO d A W g hA hW hg m
  have hEval : Continuous (fun z : V => jet (R (label z)) m (label z) t) :=
    (continuous_eval_const t).comp (hRJet.comp_continuous hLabel hLabelO)
  have hConst : Continuous (fun _ : V => (q t)⁻¹) := continuous_const
  have hFCont : Continuous F := hConst.smul hEval
  have hF : AEStronglyMeasurable F ν := hFCont.aestronglyMeasurable
  have hG (u : D → Trace T E) (hu : ContDiffOn ℝ ∞ u O) (k : ℕ) :
      MemLp (fun z => (q t)⁻¹ • jet u k (label z) t) p ν := by
    have hCont : ContinuousOn (jet u k) O := continuousOn_finiteL2Trace_parameterJets hO.uniqueDiffOn d u hu k
    obtain ⟨_,_,h⟩ := exists_uniform_normalized_trace_slice_bound (ν := ν) p q hq hL
      label hLabel hLabelL (jet u k) (hCont.mono hLO)
    exact (h t).1
  have hSame (u : D → Trace T E) (hu : ContDiffOn ℝ ∞ u O) (k : ℕ) (z : V) :
      jet u k (label z) t = orderedWordJet d (fun y => u y t) (label z) k :=
    finiteL2Trace_parameterJets_apply t hO (hLabelO z) d hu k
  have hG_mem : MemLp (fun z => (q t)⁻¹ • orderedWordJet d (fun y => g y t) (label z) m) p ν := by
    simpa only [hSame g hg] using hG g hg m
  have hU_mem (k : ℕ) (_ : k < m) :
      MemLp (fun z => (q t)⁻¹ • orderedWordJet d (fun y => W y t) (label z) k) p ν := by
    simpa only [hSame W hW] using hG W hW k
  have h := memLp_and_lpNorm_finiteL2Trace_frozen_forcing_le hp t (q t)⁻¹ hO label hLabelO d
    A W g hA hW hg m b hb hCoeff hF hG_mem hU_mem
  simpa only [G, U, hSame g hg, hSame W hW] using h

end ChaplyginBlowup.TimeSobolev
