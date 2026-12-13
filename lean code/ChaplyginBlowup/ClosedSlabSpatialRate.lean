import ChaplyginBlowup.ClosedSlabTraceCurrying
import ChaplyginBlowup.OpenAIGeometry.SmoothTimePaths

/-! The time primitive of the actual rate gives the time derivative of
the spatial derivative on the same closed slab. -/

noncomputable section

open Set ContinuousLinearMap MeasureTheory
open scoped Topology
namespace ChaplyginBlowup.TimeSobolev

open EulerContinuousTimeIntegral

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
theorem hasDerivWithinAt_spatialSliceDerivative_of_timeRate {T : ℝ} (hT : 0 ≤ T)
    {O : Set D} (hO : IsOpen O) (u F : ℝ × D → E) (G : ℝ × D → D →L[ℝ] E) :
    let I := Icc (0:ℝ) T
    (∀ x ∈ O, DifferentiableAt ℝ (fun y => u (0,y)) x) →
    ContinuousOn F (I ×ˢ O) → ContinuousOn G (I ×ˢ O) →
    (∀ x ∈ O, ∀ t : I, HasFDerivAt (fun y => F (t,y)) (G (t,x)) x) →
    (∀ x ∈ O, ∀ t : I, HasDerivWithinAt (fun s => u (s,x)) (F (t,x)) I (t:ℝ)) →
    ∀ x ∈ O, ∀ t : I,
      HasDerivWithinAt (fun s => fderiv ℝ (fun y => u (s,y)) x) (G (t,x)) I (t:ℝ) := by
  intro I hInit hF hG hSlice hRate
  obtain ⟨f,g,_,_,hFG,hf⟩ := exists_closedTrace_with_spatialFDeriv hO F G hF hG hSlice
  have hInt (x : D) (hx : x ∈ O) (t : I) : u (t,x) = u (0,x)+integral T hT (f x) t := by
    refine eq_initial_add_integral T hT (f x) (fun s => u (s,x)) (fun r => ?_) t
    rw [(hFG x hx r).1]
    exact hRate x hx r
  intro x hx t
  let Ix := fderiv ℝ (fun y => u (0,y)) x
  let L (s : I) : Trace T E →L[ℝ] E := (ContinuousMap.evalCLM ℝ s).comp (integral T hT)
  let V := integral T hT (g x)
  have hInterchange (s : I) : (L s).comp ((traceClmApply T (g x)).comp (ContinuousLinearMap.const ℝ I)) = V s := by
    apply ContinuousLinearMap.ext
    intro d
    change realIntegral T hT ((traceClmApply T (g x)) (ContinuousMap.const I d)) s = (realIntegral T hT (g x) s) d
    have h := (ContinuousLinearMap.apply ℝ E d).intervalIntegral_comp_comm (μ := (volume : Measure ℝ))
      (((g x).continuous.comp (continuous_projIcc (h := hT))).intervalIntegrable 0 (s:ℝ))
    exact h
  have hSpatial (s : I) : fderiv ℝ (fun y => u (s,y)) x = Ix + V s := by
    have hAt : HasFDerivAt (fun y => L s (f y)) (V s) x :=
      hInterchange s ▸ (L s).hasFDerivAt.comp x (hf x hx)
    have hEq : EqOn (fun y => u (s,y)) (fun y => u (0,y)+L s (f y)) O := fun y hy => hInt y hy s
    exact (((hInit x hx).hasFDerivAt.add hAt).hasFDerivWithinAt.congr' hEq hx
      |>.hasFDerivAt (hO.mem_nhds hx)).fderiv
  have hD := (integral_hasDerivWithinAt T hT (g x) t).const_add Ix
  change HasDerivWithinAt (fun s => Ix+traceExtension hT V s) (g x t) I (t:ℝ) at hD
  rw [(hFG x hx t).2] at hD
  apply hD.congr_of_mem _ t.property
  intro s hs
  rw [traceExtension,projIcc_of_mem hT hs]
  exact hSpatial ⟨s,hs⟩

end ChaplyginBlowup.TimeSobolev
