import ChaplyginBlowup.AcousticWeightedExogenousJets
import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticWeakSpatialBalance
import ChaplyginBlowup.ProductL2Slices

/-! The mass equation uses the actual original scalar source.
Desymmetrize the source and add the background mass residual on the
same trajectory before differentiating the distributional equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 10500000 in
theorem exists_slabScalarSpatialJet_representatives {T : ℝ} (n : ℕ)
    (U : List Space → TimeL2 T (HilbertSpatialL2 ℝ)) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    {u : SpaceTime → ℝ} (hu : MemLp u 2 ((timeMeasure T).prod volume))
    (hBase : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U [] t x = u (t,x)) :
    ∃ V : List Space → SpaceTime → ℝ, V [] = u ∧
      (∀ l, MemLp (V l) 2 ((timeMeasure T).prod volume)) ∧
      (∀ l, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U l t x = V l (t,x)) ∧
      ∀ l e, l.length < n → IsSlabWeakSpatialDerivative (Ioo 0 T) e (V l) (V (e::l)) := by
  classical
  let τ := timeMeasure T
  let μ := τ.prod (volume : Measure Space)
  let O : Set SpaceTime := Prod.fst ⁻¹' Ioo 0 T
  let P := productL2Slices (E := ℝ) (μ := τ) (ν := (volume : Measure Space))
  let W (l : List Space) := P.symm (U l)
  let V (l : List Space) : SpaceTime → ℝ := if l = [] then u else W l
  have hV (l : List Space) : MemLp (V l) 2 μ := by
    by_cases hl : l = []
    · simpa only [V,if_pos hl] using hu
    · simpa only [V,if_neg hl] using Lp.memLp (W l)
  have hRep (l : List Space) : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), U l t x = V l (t,x) := by
    by_cases hl : l = []
    · subst l
      simpa only [V,if_pos rfl] using hBase
    · have h := productL2Slices_ae (W l)
      rw [show P (W l) = U l from P.apply_symm_apply _] at h
      simpa only [V,if_neg hl] using h
  have hRestriction : (volume : Measure SpaceTime).restrict O ≤ μ := by
    change (volume : Measure SpaceTime).restrict O ≤
      (timeMeasure T).prod (volume : Measure Space)
    rw [timeSlab_prod_eq_restrict]
    exact Measure.restrict_mono (preimage_mono Ioo_subset_Ioc_self) le_rfl
  have hLoc (l : List Space) : LocallyIntegrableOn (V l) O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (((hV l).locallyIntegrable (by norm_num)).mono_measure hRestriction)
  refine ⟨V,if_pos rfl,hV,hRep,?_⟩
  intro l e hl
  apply IsSlabWeakSpatialDerivative.of_slice measurableSet_Ioo (hLoc l) (hLoc (e::l))
  rw [restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [hU l e hl,hRep l,hRep (e::l)] with t ht hv hw
  exact ⟨ht,hv,hw⟩

set_option maxHeartbeats 9200000 in
theorem exists_desymmetricScalar_spatialJets {T : ℝ} (hT : 0 < T) (n : ℕ)
    {c f : SpaceTime → ℝ} (D : List Space → TimeL2 T EnergySpace)
    (hD : HasTimeL2SpatialWeakDerivativesTo n D)
    (hD₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (D [] t x).fst = c (t,x)^2*f (t,x))
    (hc : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0) :
    let τ := timeMeasure T
    let I := Icc (0:ℝ) T
    let P (t : I) (x : Space) := ((c (t,x))^2)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let U (l : List Space) := acousticScalarL2.compLpL 2 τ (D l)
    ∀ (hP : ∀ t, ContDiff ℝ ∞ (P t)) (b : List Space → ℝ) (L : List Space → ℝ≥0)
      (hb : ∀ t l x, ‖orderedDerivative l (P t) x‖ ≤ b l),
      (∀ l t s x, ‖orderedDerivative l (P t) x-orderedDerivative l (P s) x‖ ≤ L l*dist t s) →
      ∃ X : List Space → TimeL2 T (HilbertSpatialL2 ℝ),
        HasTimeL2SpatialWeakDerivativesTo n X ∧
        (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x = f (t,x)) ∧
        ∀ l, ∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
          X l t = orderedJetProduct (spatialOrderedMultiplier (hP s) b (hb s)) (fun j => U j t) l := by
  intro τ I P U hP b L hb hL
  have hU : HasTimeL2SpatialWeakDerivativesTo n U :=
    hD.map acousticScalarL2 (fun _ _ _ h => h.compLpL (WithLp.fstL 2 ℝ ℝ Space))
  obtain ⟨X,hX,hSlices,hRep⟩ := exists_timeL2_spatialJets_of_localMultiplier hT.le n P hP b L hb hL U hU
  refine ⟨X,hX,?_,hSlices⟩
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), t ∈ Ioo (0:ℝ) T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hD₀,hRep,acousticScalarL2.coeFn_compLpL (D []),hTime]
    with t hDt hXt hUt hI
  let s : I := ⟨t,Ioo_subset_Icc_self hI⟩
  have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
  change U [] t = acousticScalarL2 (D [] t) at hUt
  rw [hs,hUt] at hXt
  filter_upwards [hDt,hXt,acousticScalarL2_ae (D [] t)] with x hd hx hu
  have hX : acousticScalarL2 (D [] t) x = (D [] t x).fst := hu
  rw [hx,hX,hd]
  change (c (t,x)^2)⁻¹*(c (t,x)^2*f (t,x)) = f (t,x)
  rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 (hc s x)),one_mul]

end ChaplyginBlowup.Acoustic
