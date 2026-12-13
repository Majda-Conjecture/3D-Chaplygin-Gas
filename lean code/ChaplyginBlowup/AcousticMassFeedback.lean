import ChaplyginBlowup.OrdinarySource
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! The physical pressure feedback is a bounded time-dependent operator
on the same acoustic energy space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

/-- The actual term obtained from the force `−Ω∇ψ` by the mass projection. -/
def acousticMassFeedback (a : SmallCoefficient) (Ω : SpatialL2 →L[ℝ] SpatialL2) :
    EnergySpace →L[ℝ] EnergySpace :=
  acousticVectorInsert.comp ((normalizedProjection a).comp ((-Ω).comp acousticVectorL2))

theorem acousticMassFeedback_continuousOn {I : Set ℝ}
    {a : ℝ → SmallCoefficient} {Ω : ℝ → SpatialL2 →L[ℝ] SpatialL2}
    (ha : ContinuousOn a I) (hΩ : ContinuousOn Ω I) :
    ContinuousOn (fun t => acousticMassFeedback (a t) (Ω t)) I := by
  exact (continuousOn_const (c := acousticVectorInsert)).clm_comp
    ((normalized_continuous.comp_continuousOn ha).clm_comp
      (hΩ.neg.clm_comp (continuousOn_const (c := acousticVectorL2))))

theorem acousticMassFeedback_mem (a : SmallCoefficient) (Ω : SpatialL2 →L[ℝ] SpatialL2)
    (U : EnergySpace) :
    acousticMassFeedback a Ω U ∈ AcousticGradientConstraint := by
  apply (mem_acousticGradientConstraint_iff _).2
  let H := normalizedProjection a ((-Ω) (acousticVectorL2 U))
  have h := acousticVectorL2_insert 0 H
  simpa only [acousticMassFeedback,comp_apply,H,map_zero,zero_add] using
    (show acousticVectorL2 (acousticVectorInsert H) ∈ gradientSpace (volume : Measure Space) by
      rw [show acousticVectorL2 (acousticVectorInsert H) = H by
        simpa only [map_zero,zero_add] using h]
      exact normalized_mem a _)

/-- The feedback adds only the actual mass-projected vector force. -/
theorem acousticMassFeedback_total_massEquation {ρ : Space → ℝ}
    (h₀ : 0 < ρ 0) (hρ : AEMeasurable ρ volume)
    (hSmall : ∀ᵐ x ∂(volume : Measure Space), |relativeDensity ρ x| ≤ 1/2)
    (Ω : SpatialL2 →L[ℝ] SpatialL2) (F U : EnergySpace) (J : SpatialL2)
    (hJ : acousticVectorL2 F = normalizedProjection (densityCoefficient ρ hρ hSmall) J) :
    let a := densityCoefficient ρ hρ hSmall
    let G := F+acousticMassFeedback a Ω U
    acousticScalarL2 G = acousticScalarL2 F ∧
    ∃ g : gradientSpace (volume : Measure Space),
      acousticVectorL2 G = g.val ∧
      SolvesMassEquation ρ (J-Ω (acousticVectorL2 U)) (potentialOf g,g.val) := by
  intro a G
  let H := normalizedProjection a (-(Ω (acousticVectorL2 U)))
  have hF : acousticMassFeedback a Ω U = acousticVectorInsert H := rfl
  have hS := acousticScalarL2_insert 0 H
  have hV := acousticVectorL2_insert 0 H
  simp only [map_zero,zero_add] at hS hV
  have hG : acousticVectorL2 G = normalizedProjection a (J-Ω (acousticVectorL2 U)) := by
    change acousticVectorL2 (F+acousticMassFeedback a Ω U) = _
    rw [map_add,hF,hV,hJ,sub_eq_add_neg,map_add]
  let g : gradientSpace (volume : Measure Space) :=
    ⟨normalizedProjection a (J-Ω (acousticVectorL2 U)),normalized_mem a _⟩
  refine ⟨?_,g,hG,?_⟩
  · change acousticScalarL2 (F+acousticMassFeedback a Ω U) = acousticScalarL2 F
    rw [map_add,hF,hS,add_zero]
  · exact (solves_iff_physical h₀ hρ hSmall _ _).1 (normalized_solves (potentialOf_mem g))

end ChaplyginBlowup.Acoustic
