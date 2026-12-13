import ChaplyginBlowup.L2DensityEquivalence
import ChaplyginBlowup.LagrangianWeakPiola
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Exact pullback of the physical Hilbert space on each spatial slice. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Helmholtz

/-- Flow pullback followed by square-root mass is unitary on the two spatial
Hilbert spaces. Its action is the actual weighted flow formula. -/
theorem exists_normalisedSpatialEquiv {X : Space ≃ₜ Space} {ρ w : Space → ℝ}
    (hp : MeasurePreserving X (massMeasure w) (massMeasure ρ))
    (hwm : AEMeasurable w (volume : Measure Space)) (hwp : ∀ᵐ a ∂(volume : Measure Space), 0 < w a) :
    ∃ L : Fields (massMeasure ρ) ≃ₗᵢ[ℝ] Fields volume,
      ∀ u : Fields (massMeasure ρ), ∀ᵐ a ∂(volume : Measure Space), L u a = Real.sqrt (w a) • u (X a) := by
  let V := Lp.compMeasurePreservingₗᵢ (E := Space) (p := 2) ℝ X hp
  have hInv := MeasurePreserving.symm X.toMeasurableEquiv hp
  have hV : Function.Surjective V := by
    intro g
    let y := Lp.compMeasurePreserving (X.symm : Space → Space) hInv g
    refine ⟨y,Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_compMeasurePreserving y hp,
      hp.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hInv)] with a ha ha'
    change Lp.compMeasurePreserving (X : Space → Space) hp y a = g a
    change y (X a) = g (X.symm (X a)) at ha'
    exact ha.trans (ha'.trans (congrArg (fun x => g x) (X.symm_apply_apply a)))
  let K := LinearIsometryEquiv.ofSurjective V hV
  obtain ⟨S,hS⟩ := exists_sqrtDensityL2Equiv (E := Space) hwm hwp
  refine ⟨K.trans S, fun u => ?_⟩
  have hac : (volume : Measure Space) ≪ massMeasure w :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hwm)
      (hwp.mono fun _ ha => (ENNReal.ofReal_pos.mpr ha).ne')
  filter_upwards [hS (K u), hac.ae_le (Lp.coeFn_compMeasurePreserving u hp)] with a ha hu
  change S (K u) a = _
  rw [ha]
  change Real.sqrt (w a) • Lp.compMeasurePreserving (X : Space → Space) hp u a = _
  exact congrArg (fun z : Space => Real.sqrt (w a) • z) hu

end ChaplyginBlowup.Acoustic
