import ChaplyginBlowup.PhysicalDensity
import ChaplyginBlowup.OrdinarySource
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.TimeStrongMultiplication
import ChaplyginBlowup.TimeSubspaceProjection

/-! The scalar source and the genuine mass projection of an L² vector source
give a single L² forcing in the acoustic gradient subspace. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 4200000 in
theorem exists_acousticMassForce {T : ℝ} {ρ : ℝ → Space → ℝ}
    (hρ₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    (hPath : ContinuousOn (fun t => densityCoefficient (ρ t) (hρ t) (hSmall t)) (Icc 0 T))
    (f : TimeL2 T ScalarL2) (J : TimeL2 T SpatialL2) :
    ∃ F : TimeL2 T EnergySpace, F ∈ timeSubspace AcousticGradientConstraint T ∧
      (∀ᵐ t ∂timeMeasure T, acousticScalarL2 (F t) = f t ∧
        ∃ g : gradientSpace (volume : Measure Space), acousticVectorL2 (F t) = g.val ∧
          SolvesMassEquation (ρ t) (J t) (potentialOf g,g.val)) := by
  let a (t : ℝ) := densityCoefficient (ρ t) (hρ t) (hSmall t)
  let P (t : ℝ) := normalizedProjection (a t)
  let μ := timeMeasure T
  have hP : MemLp P ⊤ μ :=
    memLp_top_of_timeContinuousOn (normalized_continuous.comp_continuousOn hPath)
  let G := boundedL2Multiplier hP J
  let s := acousticScalarInsert.compLpL 2 μ f
  let v := acousticVectorInsert.compLpL 2 μ G
  let F := s+v
  have hF : ∀ᵐ t ∂μ, F t =
      acousticScalarInsert (f t)+acousticVectorInsert (P t (J t)) := by
    filter_upwards [Lp.coeFn_add s v,acousticScalarInsert.coeFn_compLpL f,
      acousticVectorInsert.coeFn_compLpL G,boundedL2Multiplier_ae hP J] with t h₁ h₂ h₃ h₄
    change F t = s t+v t at h₁
    rw [h₁,show s t = _ from h₂,show v t = _ from h₃,h₄]
  refine ⟨F,(mem_timeSubspace_iff AcousticGradientConstraint F).2 ?_,?_⟩
  · filter_upwards [hF] with t ht
    apply (mem_acousticGradientConstraint_iff _).2
    rw [ht,acousticVectorL2_insert]
    exact normalized_mem (a t) (J t)
  · filter_upwards [hF] with t ht
    let g : gradientSpace (volume : Measure Space) := ⟨P t (J t),normalized_mem (a t) (J t)⟩
    refine ⟨by rw [ht,acousticScalarL2_insert],g,by rw [ht,acousticVectorL2_insert],?_⟩
    exact (solves_iff_physical (hρ₀ t) (hρ t) (hSmall t) _ _).1
      (normalized_solves (potentialOf_mem g))

end ChaplyginBlowup.Acoustic
