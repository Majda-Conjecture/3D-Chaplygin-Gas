import ChaplyginBlowup.TransversePhysicalEssentialBound
import ChaplyginBlowup.OrderedWordCommutatorIdentity
import ChaplyginBlowup.OrderedWordJetWithin
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! The exact ordered coefficient arrays are jointly continuous. Their
essential bound on the physical slab gives the bound at every slice. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {D H ι V : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [TopologicalSpace V]

set_option maxHeartbeats 7700000 in
omit [Fintype ι] in
theorem continuous_orderedWordJet_of_trace {T : ℝ} {O : Set D} (hO : IsOpen O)
    (label : V → D) (hLabel : Continuous label) (hImage : ∀ x, label x ∈ O)
    (d : ι → D) (A : D → Trace T H) (hA : ContDiffOn ℝ ∞ A O) (m : ℕ) :
    Continuous (fun z : Icc (0:ℝ) T × V => orderedWordJet d (fun y => A y z.1) (label z.2) m) := by
  let J (x : D) (w : Fin m → ι) := iteratedFDerivWithin ℝ m A O x (d ∘ w)
  have hOrder : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m → ι => H)).symm
  have hSlice (w : Fin m → ι) : Continuous (fun z : Icc (0:ℝ) T × V => J (label z.2) w z.1) := by
    have hWord : ContinuousOn (fun x => J x w) O :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => D) (Trace T H) (d ∘ w)).continuous.comp_continuousOn
        (hA.continuousOn_iteratedFDerivWithin hOrder hO.uniqueDiffOn)
    exact continuous_eval.comp (((hWord.comp_continuous hLabel hImage).comp continuous_snd).prodMk continuous_fst)
  have hEq (z : Icc (0:ℝ) T × V) :
      L (fun w => J (label z.2) w z.1) = orderedWordJet d (fun y => A y z.1) (label z.2) m := by
    apply PiLp.ext
    intro w
    let M : Trace T H →L[ℝ] H := ContinuousMap.evalCLM ℝ z.1
    have hMA : ContDiffOn ℝ ∞ (M ∘ A) O := M.contDiff.comp_contDiffOn hA
    have hx := hImage z.2
    have he := M.iteratedFDerivWithin_comp_left (hA _ hx) hO.uniqueDiffOn hx hOrder
    change M (iteratedFDerivWithin ℝ m A O (label z.2) (d ∘ w)) =
      orderedDerivative (List.ofFn (d ∘ w)) (M ∘ A) (label z.2)
    calc
      _ = iteratedFDerivWithin ℝ m (M ∘ A) O (label z.2) (d ∘ w) :=
        (congrArg (fun Q : D [×m]→L[ℝ] H => Q (d ∘ w)) he).symm
      _ = _ := iteratedFDerivWithin_apply_orderedWord hO hMA m (d ∘ w) hx
  have h := L.continuous.comp (continuous_pi hSlice)
  exact h.congr hEq

set_option maxHeartbeats 4400000 in
theorem orderedWordJet_trace_le_of_physical_essential_bound {T ℓ M : ℝ} (hT : 0 < T) (hℓ : 0 < ℓ)
    {O : Set (Space × ℝ)} (hO : IsOpen O) (hImage : transverseLabelAngleRegion ℓ ⊆ O)
    (d : ι → Space × ℝ) (A : Space × ℝ → Trace T H) (hA : ContDiffOn ℝ ∞ A O) (m : ℕ) :
    let μ := (Measure.comap (Subtype.val : Icc (0:ℝ) T → ℝ) volume).prod (transverseLabelAngleMeasure ℓ)
    let c (z : Icc (0:ℝ) T × transverseLabelAngleRegion ℓ) :=
      orderedWordJet d (fun y => A y z.1) (z.2 : Space × ℝ) m
    (∀ᵐ z ∂μ, ‖c z‖ ≤ M) → ∀ z, ‖c z‖ ≤ M := by
  intro μ c h
  have := transverseTimeSlabVolume_isOpenPosMeasure hT
  have := transverseLabelAngleMeasure_isOpenPosMeasure hℓ
  have hCont : Continuous c := continuous_orderedWordJet_of_trace hO Subtype.val continuous_subtype_val
    (fun z : transverseLabelAngleRegion ℓ => hImage z.property) d A hA m
  exact norm_le_of_essential_bound_of_continuous hCont h

end ChaplyginBlowup.Ray
