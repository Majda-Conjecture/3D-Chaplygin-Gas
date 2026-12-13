import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! A continuous time derivative in the uniform spatial norm identifies the
strong time derivative of the coefficient by integrating its pointwise equation. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped Topology BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {X E : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 7000000 in
theorem boundedSpatialPath_hasDerivWithinAt_of_pointwise {T : ℝ} (hT : 0 < T)
    (F G : Trace T (X →ᵇ E))
    (hD : ∀ (t : Icc (0:ℝ) T) x,
      HasDerivWithinAt (fun s => (traceExtension (E := X →ᵇ E) hT.le F s) x) (G t x) (Icc 0 T) t)
    (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (traceExtension hT.le F) (G t) (Icc 0 T) t := by
  let f := traceExtension hT.le F
  let g := traceExtension hT.le G
  have hf : Continuous f := F.continuous.comp continuous_projIcc
  have hg : Continuous g := G.continuous.comp continuous_projIcc
  have hInt (b : ℝ) (hb : b ∈ Icc (0:ℝ) T) : (∫ s in 0..b, g s) = f b-f 0 := by
    apply BoundedContinuousFunction.ext
    intro x
    let L : (X →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
    change L (∫ s in 0..b, g s) = L (f b-f 0)
    rw [← L.intervalIntegral_comp_comm (hg.intervalIntegrable 0 b),map_sub]
    have hc := L.continuous.comp hg
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb.1
      (L.continuous.comp hf).continuousOn _ (hc.intervalIntegrable 0 b)
    intro s hs
    have hS : s < T := hs.2.trans_le hb.2
    have hMem : s ∈ Icc (0:ℝ) T := ⟨hs.1.le,hS.le⟩
    have h := (hD ⟨s,hMem⟩ x).hasDerivAt (Icc_mem_nhds hs.1 hS)
    change HasDerivWithinAt (fun r => f r x) (g s x) (Ioi s) s
    simpa only [f,g,traceExtension,
      projIcc_of_mem hT.le hMem] using h.hasDerivWithinAt (s := Ioi s)
  have ht : g t = G t := by
    simp only [g,traceExtension,projIcc_of_mem hT.le t.property,Subtype.eta]
  have hAt := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 (t:ℝ)) (hg.stronglyMeasurableAtFilter volume (𝓝 (t:ℝ))) hg.continuousAt
  rw [ht] at hAt
  have hF (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : f s = f 0+(∫ u in 0..s, g u) := by
    rw [hInt s hs]
    abel
  exact (hAt.const_add (f 0)).hasDerivWithinAt.congr hF (hF t t.property)

end ChaplyginBlowup.Acoustic
