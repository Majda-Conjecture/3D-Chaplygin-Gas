import ChaplyginBlowup.AcousticSymmetricForceIdentification
import ChaplyginBlowup.SlabMassGradientRegularity
import ChaplyginBlowup.SlabSpatialWeakDerivative
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! The actual symmetrized acoustic source preserves its finite
spatial regularity when the mass projection is applied. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 18000000 in
theorem exists_massProjectedAcousticForce_spatialJets {T κ : ℝ} (n : ℕ) (hκ : 0 < κ)
    (ρ : ℝ → Space → ℝ) (hρ₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space))
    (hPos : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), κ ≤ ρ t x)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2)
    (hPath : ContinuousOn (fun t => densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t))
      (Icc 0 T)) (X : List Space → TimeL2 T EnergySpace)
    (hX : HasTimeL2SpatialWeakDerivativesTo n X) :
    let A (l : List Space) (z : SpaceTime) := orderedDerivative l (densityOperator (ρ z.1)) z.2
    let P (t : ℝ) := massProjectedAcousticForce
      (densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t))
    let hP := massProjectedAcousticForce_continuous.comp_continuousOn hPath
    ∀ hA : ∀ l, MemLp (A l) ∞ (labelSlabMeasure T),
      (∀ l, StronglyMeasurable (A l)) →
      (∀ l, ∃ C : ℝ≥0, ∀ᵐ t ∂timeMeasure T, LipschitzWith C (fun x : Space => A l (t,x))) →
      ∃ Z : List Space → TimeL2 T EnergySpace,
        Z [] = boundedL2Multiplier (memLp_top_of_timeContinuousOn hP) (X []) ∧
        HasTimeL2SpatialWeakDerivativesTo n Z ∧
        ∀ l : List Space, l.length ≤ n →
          let L := slabSpatialSlices T
          let V (j : List Space) := L (acousticVectorL2.compLpL 2 (timeMeasure T) (X j))
          let W (j : List Space) := L (acousticVectorL2.compLpL 2 (timeMeasure T) (Z j))
          let B (j : List Space) := spaceFirstSlabMultiplier (hA j)
          let C := B [] (V l)+spatialWeakCommutator B (fun j => V j-W j) l
          κ*‖W l‖ ≤ ‖C‖ ∧
          ∀ᵐ t ∂timeMeasure T,
            let G := gradientSpace (volume : Measure Space)
            let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
            G.starProjection (M (L.symm (W l) t)) = G.starProjection (L.symm C t) := by
  intro A P hP hA hMeas hLip
  let τ := timeMeasure T
  let L := slabSpatialSlices T
  let F := boundedL2Multiplier (memLp_top_of_timeContinuousOn hP) (X [])
  let U (l : List Space) := acousticScalarL2.compLpL 2 τ (X l)
  let V (l : List Space) := acousticVectorL2.compLpL 2 τ (X l)
  let Y := acousticVectorL2.compLpL 2 τ F
  have hU : HasTimeL2SpatialWeakDerivativesTo n U := hX.map acousticScalarL2
    (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space))
  have hV : HasTimeL2SpatialWeakDerivativesTo n V := hX.map acousticVectorL2
    (fun _ _ _ h => h.compLpL (WithLp.sndL 2 ℝ ℝ Space))
  have hLV : HasSpatialWeakDerivativesTo n (fun l => L (V l)) := fun l e hl =>
    isSpatialWeakDerivative_slabSpatialSlices (hV l e hl)
  have hY : ∀ᵐ t ∂τ, let W := gradientSpace (volume : Measure Space)
      let M := spatialCoefficientL2 (densityOperator_memLp (hρ t))
      Y t ∈ W ∧ W.starProjection (M (Y t)) = W.starProjection (M (L.symm (L (V [])) t)) := by
    filter_upwards [boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hP) (X []),
      acousticVectorL2.coeFn_compLpL F,acousticVectorL2.coeFn_compLpL (X [])] with t ht hy hv
    rw [L.symm_apply_apply]
    let a := densityCoefficient (ρ t) (hρ t).1.aemeasurable (hSmall t)
    let J := V [] t
    have he : Y t = normalizedProjection a J := by
      rw [show Y t = acousticVectorL2 (F t) from hy,show F t = P t (X [] t) from ht,
        massProjectedAcousticForce_vector,show J = acousticVectorL2 (X [] t) from hv]
    let g : gradientSpace (volume : Measure Space) := ⟨normalizedProjection a J,normalized_mem a J⟩
    have h := (solves_iff_physical (hρ₀ t) (hρ t).1.aemeasurable (hSmall t) J
      (potentialOf g,g.val)).1 (normalized_solves (potentialOf_mem g))
    rw [he]
    exact ⟨g.property,h.densityProjectedEquation (hρ t)⟩
  have hProjection := exists_physicalProjectedGradient_slabJets n hκ hρ hPos
    (fun l => L (V l)) hLV Y hY hA hMeas hLip
  rcases hProjection with ⟨B,hB₀,hB,hProjectionEq⟩
  let W (l : List Space) := L.symm (B l)
  have hW : HasTimeL2SpatialWeakDerivativesTo n W := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    change IsSpatialWeakDerivative e (L (L.symm (B l))) (L (L.symm (B (e::l))))
    simpa only [L.apply_symm_apply] using hB l e hl
  let C (l : List Space) := acousticScalarInsert.compLpL 2 τ (U l)
  let D (l : List Space) := acousticVectorInsert.compLpL 2 τ (W l)
  have hC : HasTimeL2SpatialWeakDerivativesTo n C := hU.map acousticScalarInsert
    (fun _ _ _ h => h.compLpL (energyPairMap.comp (inl ℝ ℝ Space)))
  have hD : HasTimeL2SpatialWeakDerivativesTo n D := hW.map acousticVectorInsert
    (fun _ _ _ h => h.compLpL (energyPairMap.comp (inr ℝ ℝ Space)))
  have hVector (l : List Space) :
      acousticVectorL2.compLpL 2 τ ((C+D) l) = W l := by
    change acousticVectorL2.compLpL 2 τ (C l+D l) = W l
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (C l) (D l),acousticScalarInsert.coeFn_compLpL (U l),
      acousticVectorInsert.coeFn_compLpL (W l),acousticVectorL2.coeFn_compLpL (C l+D l)]
      with t hsum hs hv hvec
    rw [show acousticVectorL2.compLpL 2 τ (C l+D l) t = _ from hvec,
      show (C l+D l) t = C l t+D l t from hsum,
      show C l t = acousticScalarInsert (U l t) from hs,
      show D l t = acousticVectorInsert (W l t) from hv,acousticVectorL2_insert]
  refine ⟨C+D,?_,hC.add hD,?_⟩
  · have hW₀ : W [] = Y := by
      change L.symm (B []) = Y
      rw [hB₀,L.symm_apply_apply]
    change C []+D [] = F
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (C []) (D []),acousticScalarInsert.coeFn_compLpL (U []),
      acousticVectorInsert.coeFn_compLpL (W []),acousticScalarL2.coeFn_compLpL (X []),
      acousticVectorL2.coeFn_compLpL F,boundedL2Multiplier_ae (memLp_top_of_timeContinuousOn hP) (X [])]
      with t hsum hs hv hu hy hf
    rw [show (C []+D []) t = C [] t+D [] t from hsum,
      show C [] t = acousticScalarInsert (U [] t) from hs,
      show D [] t = acousticVectorInsert (W [] t) from hv,hW₀,show Y t = acousticVectorL2 (F t) from hy]
    apply acousticEnergy_eq_of_components_eq
    · rw [acousticScalarL2_insert,show U [] t = acousticScalarL2 (X [] t) from hu,
        show F t = P t (X [] t) from hf,massProjectedAcousticForce_scalar]
    · rw [acousticVectorL2_insert]
  · intro l hl L' V' W' B' C'
    have hW' (j : List Space) : W' j = B j := by
      change L (acousticVectorL2.compLpL 2 τ ((C+D) j)) = B j
      rw [hVector,L.apply_symm_apply]
    have hEqW : W' = B := funext hW'
    dsimp only [C']
    rw [hEqW]
    have hh := hProjectionEq l hl
    exact ⟨hh.1.trans (Submodule.norm_starProjection_apply_le _ _),hh.2.2.2⟩

end ChaplyginBlowup.Acoustic
