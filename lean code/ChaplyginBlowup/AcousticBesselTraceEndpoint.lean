import ChaplyginBlowup.AcousticBesselPotentialTime
import ChaplyginBlowup.TimeGraphMapTrace

/-! The smoothed time graph and the original acoustic trace give the
same initial vector. The graph has zero initial value by equality of
the continuous representatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

set_option maxHeartbeats 7600000 in
theorem AcousticDriveSolution.besselPotentialGradient_initial_trace
    {T : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v G : SpaceTime → Space}
    {f : SpaceTime → ℝ} (Z : AcousticDriveSolution T hT c v f G) (i : Fin 3)
    (U : TimeL2 T ScalarL2)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => Z.state.q (t,x) i) =ᵐ[volume] U t)
    (J : H1 (E := Sobolev.SpatialL2) T)
    (hJ : (J : Graph T Sobolev.SpatialL2).fst =
      ((besselGradientL2 i).comp complexifySpatialL2).compLpL 2 (timeMeasure T) U) :
    trace hT J (leftEndpoint hT.le) = 0 := by
  let P := (spatialComponent i).comp acousticVectorL2
  let V := ContinuousLinearMap.compLeftContinuous ℝ (Icc (0:ℝ) T) P Z.energyTrace
  let A := (besselGradientL2 i).comp complexifySpatialL2
  have hTmem : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))).mono
      (fun _ h => Ioc_subset_Icc_self h)
  have hV : U = traceToLp hT.le V := by
    apply Lp.ext
    filter_upwards [hU,traceToLp_ae hT.le V,hTmem] with t ht hv htM
    let s : Icc (0:ℝ) T := ⟨t,htM⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le htM
    change U t = traceToLp hT.le V t
    rw [hv,traceExtension,hs]
    change U t = spatialComponent i (acousticVectorL2 (Z.energyTrace s))
    apply Lp.ext
    filter_upwards [ht,spatialComponent_ae i (acousticVectorL2 (Z.energyTrace s)),
      acousticVectorL2_ae (Z.energyTrace s),Z.trace_rep s] with x h₀ h₁ h₂ h₃
    change U t x = spatialComponent i (acousticVectorL2 (Z.energyTrace s)) x
    have hQ : (Z.energyTrace s x).snd = Z.state.q (t,x) :=
      congrArg (fun a : AcousticFibre => a.snd) h₃.symm
    rw [h₁,h₂]
    exact h₀.symm.trans (congrArg (fun q : Space => q i) hQ.symm)
  have hTrace := trace_eq_map_of_graphValue hT A V J (hJ.trans (congrArg
    (A.compLpL 2 (timeMeasure T)) hV))
  rw [hTrace]
  change A (P (Z.energyTrace (leftEndpoint hT.le))) = 0
  rw [Z.zero_trace,map_zero,map_zero]

end ChaplyginBlowup.Acoustic
