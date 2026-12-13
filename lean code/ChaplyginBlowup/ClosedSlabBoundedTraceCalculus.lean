import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Continuous uniform spatial traces with pointwise time derivatives
give strong time derivatives on the closed slab. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open TimeSobolev

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9500000 in
theorem hasDerivWithinAt_boundedTrace_of_evaluations {T : ℝ} (hT : 0 ≤ T)
    {U D : Trace T (X →ᵇ E)}
    (hD : ∀ (s : Icc (0:ℝ) T) x, HasDerivWithinAt
      (fun r => traceExtension hT U r x) (D s x) (Icc 0 T) s)
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT U) (D t) (Icc 0 T) t := by
  let A := traceExtension hT U
  let B := traceExtension hT D
  have hA : Continuous A := U.continuous.comp continuous_projIcc
  have hB : Continuous B := D.continuous.comp continuous_projIcc
  have hBt : B t = D t := by simp only [B,traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta]
  let I (s : ℝ) := A t + ∫ r in (t:ℝ)..s,B r
  have he : EqOn I A (Icc 0 T) := by
    intro s hs
    ext x
    let ev : (X →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
    have hInt : IntervalIntegrable B volume (t:ℝ) s := hB.intervalIntegrable _ _
    have hCalc : ∫ r in (t:ℝ)..s, ev (B r) = ev (A s)-ev (A t) := by
      apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (ev.continuous.comp hA).continuousOn _ ((ev.continuous.comp hB).intervalIntegrable _ _)
      intro r hr
      have hr₀ : 0 < r := (le_min t.property.1 hs.1).trans_lt hr.1
      have hrT : r < T := hr.2.trans_le (max_le t.property.2 hs.2)
      let rI : Icc (0:ℝ) T := ⟨r,hr₀.le,hrT.le⟩
      have h := hD rI x
      change HasDerivWithinAt (fun u => ev (A u)) (D rI x) (Icc 0 T) r at h
      change HasDerivWithinAt (fun u => ev (A u)) (ev (B r)) (Ioi r) r
      rw [show ev (B r) = D rI x by
        change ev (D (projIcc 0 T hT r)) = _
        rw [show projIcc 0 T hT r = rI from projIcc_of_mem hT rI.property]
        rfl]
      exact (h.hasDerivAt (Icc_mem_nhds hr₀ hrT)).hasDerivWithinAt
    change ev (A t + ∫ r in (t:ℝ)..s,B r) = ev (A s)
    rw [map_add,← ev.intervalIntegral_comp_comm hInt,hCalc,add_sub_cancel]
  have hI : HasDerivAt I (B t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hB.intervalIntegrable (t:ℝ) t)
      hB.stronglyMeasurable.stronglyMeasurableAtFilter hB.continuousAt).const_add _
  rw [← hBt]
  exact hI.hasDerivWithinAt.congr (fun _ hs => (he hs).symm) (he t.property).symm

end ChaplyginBlowup.Seed
