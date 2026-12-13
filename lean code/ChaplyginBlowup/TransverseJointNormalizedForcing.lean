import ChaplyginBlowup.FiniteL2FrozenTraceContinuity

/-! Joint continuity uses the actual time extension on the closed slab.
The normalization is the same positive time trace at every label. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.TimeSobolev

variable {V D E ι : Type*} [TopologicalSpace V] [Fintype ι]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 3700000 in
theorem continuous_joint_normalized_finiteL2Trace_frozen_forcing
    {T : ℝ} (hT : 0 ≤ T) (q : Trace T ℝ) (hq : ∀ t, 0 < q t)
    {O : Set D} (hO : IsOpen O) (label : V → D) (hCont : Continuous label) (hLabel : ∀ z, label z ∈ O)
    (d : ι → D) (A : D → Trace T (E →L[ℝ] E)) (W g : D → Trace T E)
    (hA : ContDiffOn ℝ ∞ A O) (hW : ContDiffOn ℝ ∞ W O) (hg : ContDiffOn ℝ ∞ g O) (m : ℕ) :
    let R (x y : D) := traceClmApply T (A y-A x) (W y)+g y
    let J (x : D) := finiteL2Trace (fun w : Fin m → ι => iteratedFDerivWithin ℝ m (R x) O x (d ∘ w))
    Continuous (fun z : ℝ × V => (traceExtension hT q z.1)⁻¹ • traceExtension hT (J (label z.2)) z.1) := by
  intro R J
  have hJ : ContinuousOn J O := continuousOn_finiteL2Trace_frozen_forcing hO d A W g hA hW hg m
  have hFamily : Continuous (fun x => J (label x)) := hJ.comp_continuous hCont hLabel
  let t (z : ℝ × V) := projIcc 0 T hT z.1
  have ht : Continuous t := continuous_projIcc.comp continuous_fst
  have hF : Continuous (fun z : ℝ × V => J (label z.2) (t z)) :=
    continuous_eval.comp ((hFamily.comp continuous_snd).prodMk ht)
  have hInv : Continuous (fun z : ℝ × V => (q (t z))⁻¹) :=
    (q.continuous.comp ht).inv₀ (fun z => (hq (t z)).ne')
  exact hInv.smul hF

end ChaplyginBlowup.TimeSobolev
