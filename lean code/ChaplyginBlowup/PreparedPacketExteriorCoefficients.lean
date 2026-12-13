import ChaplyginBlowup.ManuscriptNewtonTrialRadialEnvelope

/-! The six first-order Newton coefficients depend only on the local
physical state. This is used in the exterior of the actual wave packet. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Acoustic

theorem newtonFirstOrderCoefficients_eq_of_eventuallyEq {z : SpaceTime}
    {c c' : SpaceTime → ℝ} {v v' : SpaceTime → Space}
    (hc : c =ᶠ[𝓝 z] c') (hv : v =ᶠ[𝓝 z] v') :
    newtonFirstOrderCoefficients c v z = newtonFirstOrderCoefficients c' v' z := by
  have hTendsto : Tendsto (fun y : Space => (z.1,y)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hcX : (fun y : Space => c (z.1,y)) =ᶠ[𝓝 z.2] (fun y => c' (z.1,y)) := hc.comp_tendsto hTendsto
  have hvX : (fun y : Space => v (z.1,y)) =ᶠ[𝓝 z.2] (fun y => v' (z.1,y)) := hv.comp_tendsto hTendsto
  have hInv : (fun q => (c q)⁻¹) =ᶠ[𝓝 z] (fun q => (c' q)⁻¹) := hc.fun_comp (fun s => s⁻¹)
  have hDiv : spatialDivergence v z = spatialDivergence v' z := by
    unfold spatialDivergence divergence
    rw [hvX.fderiv_eq]
  have hGamma : relativeMassResidual (fun q => (c q)⁻¹) v z = relativeMassResidual (fun q => (c' q)⁻¹) v' z := by
    unfold relativeMassResidual materialDerivative
    simp only [hDiv,hInv.fderiv_eq,hc.eq_of_nhds,hv.eq_of_nhds]
  unfold newtonFirstOrderCoefficients timePartial velocityJacobian
  rw [hGamma,hc.fderiv_eq,hv.fderiv_eq,hcX.fderiv_eq,hvX.fderiv_eq]

end ChaplyginBlowup.Acoustic
