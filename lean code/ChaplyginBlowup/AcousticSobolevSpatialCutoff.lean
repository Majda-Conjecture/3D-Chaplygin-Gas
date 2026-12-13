import ChaplyginBlowup.AcousticCanonicalCutoffPotential
import ChaplyginBlowup.SobolevCutoffLimit

/-! With the actual weak product gradient, ordinary and annular source
potentials have their canonical representatives after a spatial cutoff. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Helmholtz

/-- Multiply a canonical weak potential by the actual smooth compact
spatial factor, allowing that factor to depend on the original time. -/
theorem Variables.Sobolev.mul_compactSpatialCoefficient {τ : Measure ℝ}
    {U : Variables ℝ} (hU : U.Sobolev τ) {a p : SpaceTime → ℝ}
    (hp : AEStronglyMeasurable p (τ.prod volume))
    (ha : AEStronglyMeasurable a (τ.prod volume))
    (hGrad : AEStronglyMeasurable (fun z : SpaceTime => gradient (fun x => a (z.1,x)) z.2) (τ.prod volume))
    (haSlice : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => a (t,x)) ∧ HasCompactSupport (fun x => a (t,x))) :
    (⟨p,fun z => a z • U.q z+U.potential z • gradient (fun x => a (z.1,x)) z.2,
      fun z => a z*U.potential z⟩ : Variables ℝ).Sobolev τ := by
  refine ⟨hp,(ha.smul hU.q_meas).add (hU.potential_meas.smul hGrad),ha.mul hU.potential_meas,?_⟩
  filter_upwards [hU.slices,haSlice] with t ht ha'
  obtain ⟨g,hq,hψ⟩ := ht
  obtain ⟨G,hG,hΨ⟩ := exists_canonicalPotential_mul_compact ha'.1 ha'.2 g
  refine ⟨G,?_,?_⟩
  · filter_upwards [hG,hq,hψ] with x hx hqx hψx
    change a (t,x) • U.q (t,x)+U.potential (t,x) • gradient (fun y => a (t,y)) x = G.val x
    rw [hqx,hψx,hx]
  · filter_upwards [hΨ,hψ] with x hx hy
    change a (t,x)*U.potential (t,x) = Helmholtz.potentialOf G x
    rw [hy,hx]

/-- The original cutoff has both its original physical Sobolev gradient
and its original normalized potential. -/
theorem Variables.Sobolev.spatialCut_preserves {τ : Measure ℝ} {U : Variables ℝ}
    (hU : U.Sobolev τ) {R : ℝ} (hR : 0 < R) : (U.spatialCut R).Sobolev τ := by
  let χ := outerCutoff R
  have hχ := outerCutoff_smooth R
  have hK := outerCutoff_compact hR
  have ha : AEStronglyMeasurable (fun z : SpaceTime => χ z.2) (τ.prod volume) :=
    (hχ.continuous.comp continuous_snd).aestronglyMeasurable
  have hGrad : AEStronglyMeasurable (fun z : SpaceTime => gradient χ z.2) (τ.prod volume) :=
    ((smooth_gradient hχ).continuous.comp continuous_snd).aestronglyMeasurable
  exact hU.mul_compactSpatialCoefficient (ha.mul hU.p_meas) ha hGrad
    (Eventually.of_forall fun _ => ⟨hχ,hK⟩)

end ChaplyginBlowup.Acoustic
