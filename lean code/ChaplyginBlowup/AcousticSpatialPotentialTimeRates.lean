import ChaplyginBlowup.AcousticSpatialKernelPrimitive
import ChaplyginBlowup.SpatialSmoothL2
import ChaplyginBlowup.NewtonianPoisson

/-! The time rates of the actual mollified potential and its gradient come
from the same weak potential equation and the differentiated spatial kernel. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Newtonian

/-- In the potential equation, pure spatial smoothing gives the absolutely
continuous potential and gradient components with the actual source rates. -/
theorem WeakBalanceOn.spatialPotential_timeRates {T : ℝ} (hT : 0 < T)
    {u b : SpaceTime → ℝ} (h : WeakBalanceOn (Ioo 0 T) u 0 b)
    (U : Trace T ScalarL2)
    (hU : ∀ᵐ t ∂timeMeasure T, (fun x => u (t,x)) =ᵐ[volume] traceToLp hT.le U t)
    (hu : Integrable u ((timeMeasure T).prod volume)) (hb : Integrable b ((timeMeasure T).prod volume))
    (κ : ScalarTest) (x : Space) :
    let ψ (t : ℝ) (x : Space) := spatialConvolution κ (fun y => traceExtension hT.le U t y) x
    let rate (t : ℝ) := spatialConvolution κ (fun y => b (t,y)) x
    AbsolutelyContinuousOnInterval (fun t => ψ t x) 0 T ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt (fun r => ψ r x) (rate t) t) ∧
      ∀ i : Fin 3,
        let q (t : ℝ) := gradient (ψ t) x i
        let dq (t : ℝ) := ∫ y, fderiv ℝ (κ : Space → ℝ) (x-y) (axis i) * b (t,y)
        AbsolutelyContinuousOnInterval q 0 T ∧
          (∀ᵐ t ∂timeMeasure T, HasDerivAt q (dq t) t) := by
  intro ψ rate
  have hV : Integrable (0 : SpaceTime → Space) ((timeMeasure T).prod volume) := integrable_zero _ _ _
  have hBase := h.spatialKernel_absolutelyContinuous hT U hU hu hb hV κ x
  have hZero (t : ℝ) (θ : ScalarTest) : (∫ y, ⟪(0 : SpaceTime → Space) (t,y),gradient θ (x-y)⟫) = 0 := by simp
  simp only [hZero,add_zero] at hBase
  refine ⟨hBase.2.1,hBase.2.2,?_⟩
  intro i q dq
  let θ := coordinateTest κ i
  have hQ (t : ℝ) : q t = ∫ y, θ (x-y)*traceExtension hT.le U t y := by
    change gradient (spatialConvolution κ (fun y => traceExtension hT.le U t y)) x i = _
    rw [← inner_axis,inner_gradient_left,spatialConvolution_fderiv κ.contDiff κ.hasCompactSupport
      (Lp.memLp (traceExtension hT.le U t))]
    rfl
  have hRate (t : ℝ) : dq t = ∫ y, θ (x-y)*b (t,y) := rfl
  have hK := h.spatialKernel_absolutelyContinuous hT U hU hu hb hV θ x
  simp only [hZero,add_zero] at hK
  rw [show q = (fun t => ∫ y, θ (x-y)*traceExtension hT.le U t y) from funext hQ,
    show dq = (fun t => ∫ y, θ (x-y)*b (t,y)) from funext hRate]
  exact hK.2

end ChaplyginBlowup.Acoustic
