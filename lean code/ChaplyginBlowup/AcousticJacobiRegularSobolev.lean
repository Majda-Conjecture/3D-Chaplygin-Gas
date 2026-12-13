import ChaplyginBlowup.AcousticJacobiRealSourceBudget
import ChaplyginBlowup.PiolaFixedSobolevBudget

/-! The coordinate estimates for the ordinary source control the
physical time-Sobolev norm of that same real vector. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6500000 in
theorem exists_originalJacobiSource_Sobolev_bound {T C : ℝ} {ρ : SpaceTime → ℝ}
    (hC : 0 ≤ C) (hLower : slabVolume T ≤ ENNReal.ofReal C • slabMassMeasure T ρ)
    (n : ℕ) (G : MassSlabL2 T ρ)
    (Z : Fin 3 → List Space → TimeL2 T Sobolev.SpatialL2)
    (hZ : ∀ i, HasTimeL2SpatialWeakDerivativesTo n (Z i))
    (S : Fin 3 → SpaceTime → ℂ)
    (hS : ∀ i, ∀ᵐ t ∂timeMeasure T, (fun x => S i (t,x)) =ᵐ[volume] Z i [] t)
    (hReal : ∀ i, ∀ᵐ z ∂slabVolume T, (S i z).re = G z i)
    (B : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hNorm : ∀ i (I : List (Fin 3)), I.length ≤ n → ‖Z i (I.map axis)‖ ≤ B i) :
    let M (i : Fin 3) := (spatialAxisInsert i).comp (Complex.reCLM.compLpL 2 (volume : Measure Space))
    ∃ V : List Space → spaceFirstL2 T,
      HasSpatialWeakDerivativesTo n V ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V []) t x = G (t,x)) ∧
      labelTimeSobolevNorm V n ≤ (2:ℝ)^n*(∑ i, ‖M i‖*B i) := by
  intro M
  obtain ⟨V,hV,hRep,hCoord⟩ := exists_originalJacobiSource_spatialJets_bound hC hLower n G Z hZ S hS hReal
  refine ⟨V,hV,hRep,labelTimeSobolevNorm_le_of_wordMaximum V n
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hB i)) ?_⟩
  intro k hk
  apply Finset.sup'_le
  intro i _
  let I := List.ofFn i
  have hI : I.length ≤ n := by simpa only [I,List.length_ofFn] using hk
  exact (hCoord (I.map axis) (by simpa only [List.length_map] using hI)).trans
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hNorm j I hI) (norm_nonneg _))

end ChaplyginBlowup.Acoustic
