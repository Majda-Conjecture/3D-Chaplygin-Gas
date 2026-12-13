import ChaplyginBlowup.MassHelmholtzOriginReflection
import ChaplyginBlowup.OrdinarySource

/-! The L⁶ potential and its L² gradient reflect as a pair. Uniqueness
fixes the actual potential used in the acoustic equations. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal ContDiff NNReal
namespace ChaplyginBlowup.Helmholtz

def originReflectPotential : Potential →L[ℝ] Potential :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := (6:ℝ≥0∞)) ℝ
    (fun x : Space => -x) (Measure.measurePreserving_neg volume)).toContinuousLinearMap

theorem originReflectPotential_ae (u : Potential) :
    (originReflectPotential u : Space → ℝ) =ᵐ[volume] fun x => u (-x) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

def originReflectScalarTest (φ : ScalarTest) : ScalarTest :=
  ⟨fun x => φ (-x),φ.contDiff.comp contDiff_neg,
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg Space),fun _ _ => trivial⟩

private theorem testValue_ae (φ : ScalarTest) :
    (testValue φ : Space → ℝ) =ᵐ[volume] φ :=
  (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).coeFn_toLp

set_option maxHeartbeats 9500000 in
theorem homogeneousSpace_originReflection {μ : Measure Space} [IsLocallyFiniteMeasure μ]
    (h : MeasurePreserving (fun x : Space => -x) μ μ) {u : Potential} {g : Fields μ}
    (hg : (u,g) ∈ homogeneousSpace μ) :
    (originReflectPotential u,originReflectFields h g) ∈ homogeneousSpace μ := by
  let S := (testValue.prod (testGradient μ)).range
  let R : Potential × Fields μ →L[ℝ] Potential × Fields μ :=
    (originReflectPotential.comp (fst ℝ Potential (Fields μ))).prod
      ((originReflectFields h).toContinuousLinearMap.comp (snd ℝ Potential (Fields μ)))
  have hS : S.map R.toLinearMap ≤ S := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨φ,rfl⟩ := hx
    let ψ := originReflectScalarTest φ
    refine ⟨ψ,Prod.ext ?_ ?_⟩
    · change testValue ψ = originReflectPotential (testValue φ)
      apply Lp.ext
      filter_upwards [testValue_ae ψ,originReflectPotential_ae (testValue φ),
        (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae_eq_comp
          (testValue_ae φ)] with x hψ hR hφ
      exact hψ.trans (hR.trans hφ).symm
    · change testGradient μ ψ = originReflectFields h (testGradient μ φ)
      apply Lp.ext
      filter_upwards [testGradient_ae μ ψ,originReflectFields_ae h (testGradient μ φ),
        h.quasiMeasurePreserving.ae_eq_comp (testGradient_ae μ φ)] with x hψ hR hφ
      have he := gradient_comp_originReflection (φ : Space → ℝ) φ.contDiff x
      exact hψ.trans (he.trans ((hR.trans (congrArg Neg.neg hφ)).symm))
  have hMap : S.topologicalClosure.map R.toLinearMap ≤ S.topologicalClosure :=
    (S.topologicalClosure_map R).trans (Submodule.topologicalClosure_mono hS)
  exact hMap ⟨(u,g),hg,rfl⟩

set_option maxHeartbeats 6500000 in
theorem potentialOf_originReflection (g : gradientSpace (volume : Measure Space)) :
    let h := Measure.measurePreserving_neg (volume : Measure Space)
    potentialOf ⟨originReflectFields h g.val,originReflectFields_mem_gradientSpace h g.property⟩ =
      originReflectPotential (potentialOf g) := by
  intro h
  let g' : gradientSpace (volume : Measure Space) :=
    ⟨originReflectFields h g.val,originReflectFields_mem_gradientSpace h g.property⟩
  have hU := unique_potential volume 1 (by simp) g'.property
  exact hU.unique (potentialOf_mem g') (homogeneousSpace_originReflection h (potentialOf_mem g))

end ChaplyginBlowup.Helmholtz
