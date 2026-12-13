import ChaplyginBlowup.AcousticSpatialConvolutionFlux
import ChaplyginBlowup.AcousticSpatialKernelPrimitive

/-! The actual mollified pressure trace uses the original flux divergence
and source under pure spatial convolution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Distributions

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

/-- The same pressure trace is absolutely continuous after spatial smoothing.
Its derivative is the divergence of the true convolved flux plus the
convolution of the actual scalar source. -/
theorem WeakBalanceOn.spatialPressure_timeRates {T : ℝ} (hT : 0 < T)
    {u b : SpaceTime → ℝ} {V : SpaceTime → Space} (h : WeakBalanceOn (Ioo 0 T) u V b)
    (U : Trace T ScalarL2)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le U t)
    (hu : Integrable u ((timeMeasure T).prod volume)) (hb : Integrable b ((timeMeasure T).prod volume))
    (hV : Integrable V ((timeMeasure T).prod volume)) (κ : ScalarTest) (x : Space) :
    let p (t : ℝ) := spatialConvolution κ (fun y => traceExtension hT.le U t y) x
    let Dp (t : ℝ) := divergence (spatialConvolution κ (fun y => V (t,y))) x +
      spatialConvolution κ (fun y => b (t,y)) x
    AbsolutelyContinuousOnInterval p 0 T ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt p (Dp t) t := by
  intro p Dp
  obtain ⟨_,hAC,hRate⟩ := h.spatialKernel_absolutelyContinuous hT U hU hu hb hV κ x
  refine ⟨hAC,?_⟩
  filter_upwards [hRate,hV.prod_right_ae] with t ht hVt
  have hDiv := divergence_spatialConvolution_eq_of_locallyIntegrable κ hVt.locallyIntegrable x
  change HasDerivAt p (divergence (spatialConvolution κ (fun y => V (t,y))) x +
    (∫ y, κ (x-y)*b (t,y))) t
  rw [hDiv,add_comm]
  exact ht

end ChaplyginBlowup.Acoustic
