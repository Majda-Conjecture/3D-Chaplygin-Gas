import ChaplyginBlowup.AcousticSpatialConvolutionFlux
import ChaplyginBlowup.SpatialMollifierRepresentative
import ChaplyginBlowup.TimeSobolevTrace

/-! The spatially mollified potential and pressure traces are jointly
continuous, with the original time endpoints and actual spatial derivatives. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff Convolution RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

/-- Compact support persists under actual pure spatial convolution even
when the original support is expressed for a Lebesgue representative. -/
theorem hasCompactSupport_spatialConvolution_of_ae_support {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : ScalarTest)
    {S : Set Space} (hS : IsCompact S) {u : Space → E}
    (hu : ∀ᵐ y ∂volume, y ∉ S → u y = 0) :
    HasCompactSupport (spatialConvolution κ u) := by
  let U := S.indicator u
  have hU : HasCompactSupport U := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hS.isClosed
    intro y hy
    by_contra h
    exact hy (indicator_of_notMem h u)
  have hEq : U =ᵐ[volume] u := by
    filter_upwards [hu] with x hx
    by_cases h : x ∈ S
    · exact indicator_of_mem h u
    · exact (indicator_of_notMem h u).trans (hx h).symm
  have he : spatialConvolution κ u = spatialConvolution κ U := by
    funext x
    exact integral_congr_ae (hEq.mono fun y hy => congrArg (κ (x-y) • ·) hy.symm)
  rw [he]
  exact HasCompactSupport.convolution (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip
    hU κ.hasCompactSupport

/-- A compact spatial kernel applied to the original closed energy trace
is jointly continuous without smoothing time. -/
theorem continuous_spatialConvolution_trace {T : ℝ} (hT : 0 ≤ T)
    (U : Trace T ScalarL2) (κ : ScalarTest) :
    Continuous (fun z : SpaceTime => spatialConvolution κ (fun y => traceExtension hT U z.1 y) z.2) := by
  let k := spatialTestL2 (Newtonian.reflected κ 0)
  have hRep (x : Space) : (translateSpatialL2 (-x) k : Space → ℝ) =ᵐ[volume] fun y => κ (x-y) := by
    have hK := (measurePreserving_add_left (volume : Measure Space) (-x)).quasiMeasurePreserving.ae
      (spatialTestL2_ae (Newtonian.reflected κ 0))
    filter_upwards [translateSpatialL2_ae (-x) k,hK] with y hy hk
    change k (-x+y) = Newtonian.reflected κ 0 (-x+y) at hk
    rw [hy,hk,Newtonian.reflected_apply,show 0-(-x+y) = x-y by abel]
  have he (z : SpaceTime) : spatialConvolution κ (fun y => traceExtension hT U z.1 y) z.2 =
      ⟪traceExtension hT U z.1,translateSpatialL2 (-z.2) k⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRep z.2] with y hy
    change κ (z.2-y)*traceExtension hT U z.1 y = ⟪traceExtension hT U z.1 y,translateSpatialL2 (-z.2) k y⟫
    rw [hy,Real.inner_apply,mul_comm]
  simp only [he]
  exact (U.continuous.comp (continuous_projIcc.comp continuous_fst)).inner
    ((continuous_translateSpatialL2 k).comp continuous_snd.neg)

/-- Spatial gradients of the same closed trace have a jointly continuous
representative obtained from the differentiated spatial kernel. -/
theorem continuous_gradient_spatialConvolution_trace {T : ℝ} (hT : 0 ≤ T)
    (U : Trace T ScalarL2) (κ : ScalarTest) :
    Continuous (fun z : SpaceTime => gradient
      (spatialConvolution κ (fun y => traceExtension hT U z.1 y)) z.2) := by
  let q (z : SpaceTime) := gradient (spatialConvolution κ (fun y => traceExtension hT U z.1 y)) z.2
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hQ (i : Fin 3) (z : SpaceTime) : q z i =
      spatialConvolution (coordinateTest κ i) (fun y => traceExtension hT U z.1 y) z.2 := by
    change gradient (spatialConvolution κ (fun y => traceExtension hT U z.1 y)) z.2 i = _
    rw [← inner_axis,inner_gradient_left,spatialConvolution_fderiv κ.contDiff κ.hasCompactSupport
      (Lp.memLp (traceExtension hT U z.1))]
    rfl
  have h (i : Fin 3) : Continuous (fun z => q z i) := by
    simp only [hQ]
    exact continuous_spatialConvolution_trace hT U (coordinateTest κ i)
  have hL : Continuous (fun z => L (q z)) := continuous_pi h
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using L.symm.continuous.comp hL

end ChaplyginBlowup.Acoustic
