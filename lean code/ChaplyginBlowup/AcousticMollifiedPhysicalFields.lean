import ChaplyginBlowup.AcousticMollifiedCutoffGradient
import ChaplyginBlowup.TimeSobolevTrace

/-! Read the same physical pressure, cutoff potential and weak gradient
from their genuine Bochner traces after one pure spatial convolution. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

private theorem spatialConvolution_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : ScalarTest) {a b : Space → E} (h : a =ᵐ[volume] b) :
    spatialConvolution κ a = spatialConvolution κ b := by
  funext x
  exact integral_congr_ae (h.mono fun y hy => congrArg (κ (x-y) • ·) hy)

/-- The trace representatives used in the weak energy and momentum laws
are the exact pressure and physical gradient used in the flux split. -/
theorem Variables.Sobolev.spatialConvolution_cutoffTrace_eq {T : ℝ} (hT : 0 ≤ T)
    {U : Variables ℝ} (hU : U.Sobolev (timeMeasure T))
    (P Ψ : Trace T ScalarL2) (κ : ScalarTest) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => cutField χ U.p (t,x)) =ᵐ[volume] traceToLp hT P t)
    (hΨ : ∀ᵐ t ∂timeMeasure T, (fun x => cutField χ U.potential (t,x)) =ᵐ[volume] traceToLp hT Ψ t) :
    ∀ᵐ t ∂timeMeasure T,
      spatialConvolution κ (fun y => traceExtension hT P t y) =
        spatialConvolution κ (fun y => cutField χ U.p (t,y)) ∧
      spatialConvolution κ (fun y => traceExtension hT Ψ t y) =
        spatialConvolution κ (fun y => cutField χ U.potential (t,y)) ∧
      gradient (spatialConvolution κ (fun y => traceExtension hT Ψ t y)) =
        spatialConvolution κ (fun y => localizedGradient χ U.potential U.q (t,y)) := by
  filter_upwards [hP,hΨ,traceToLp_ae hT P,traceToLp_ae hT Ψ,
    hU.gradient_spatialConvolution_cutoff κ hχ] with t hp hψ hep heψ hq
  have hPc := spatialConvolution_congr κ (hp.trans (EventuallyEq.of_eq
    (congrArg (fun u : ScalarL2 => (u : Space → ℝ)) hep)))
  have hΨc := spatialConvolution_congr κ (hψ.trans (EventuallyEq.of_eq
    (congrArg (fun u : ScalarL2 => (u : Space → ℝ)) heψ)))
  exact ⟨hPc.symm,hΨc.symm,(congrArg gradient hΨc.symm).trans hq⟩

end ChaplyginBlowup.Acoustic
