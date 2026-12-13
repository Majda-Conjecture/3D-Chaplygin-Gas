import ChaplyginBlowup.AcousticSpatialPotentialTimeRates
import ChaplyginBlowup.AcousticSpatialConvolutionFlux
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Assemble the actual gradient rates of the same spatially mollified
potential into the vector derivative used in the acoustic energy law. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

/-- The vector time derivative of the spatially mollified gradient is the
gradient of the actual mollified potential rate. -/
theorem WeakBalanceOn.spatialPotential_gradientTimeRate {T : ℝ} (hT : 0 < T)
    {u b : SpaceTime → ℝ} (h : WeakBalanceOn (Ioo 0 T) u 0 b)
    (U : Trace T ScalarL2)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le U t)
    (hu : Integrable u ((timeMeasure T).prod volume)) (hb : Integrable b ((timeMeasure T).prod volume))
    (κ : ScalarTest) (x : Space) :
    let ψ (t : ℝ) := spatialConvolution κ (fun y => traceExtension hT.le U t y)
    let rate (t : ℝ) := spatialConvolution κ (fun y => b (t,y))
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (fun r => gradient (ψ r) x) (gradient (rate t) x) t := by
  intro ψ rate
  have hEach (i : Fin 3) := ((h.spatialPotential_timeRates hT U hU hu hb κ x).2.2 i).2
  filter_upwards [ae_all_iff.mpr hEach,hb.prod_right_ae] with t ht hbt
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hd : HasDerivAt (fun r => L (gradient (ψ r) x)) (L (gradient (rate t) x)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt (fun r => gradient (ψ r) x i) (gradient (rate t) x i) t
    have he : gradient (rate t) x i =
        ∫ y, fderiv ℝ (κ : Space → ℝ) (x-y) (axis i)*b (t,y) := by
      rw [← inner_axis,inner_gradient_left]
      exact spatialConvolution_fderiv_of_locallyIntegrable κ hbt.locallyIntegrable x (axis i)
    rw [he]
    exact ht i
  simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
    L.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

end ChaplyginBlowup.Acoustic
