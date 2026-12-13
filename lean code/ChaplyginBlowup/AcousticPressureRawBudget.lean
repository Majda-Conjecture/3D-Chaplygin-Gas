import ChaplyginBlowup.AcousticContinuousPressureResidual
import ChaplyginBlowup.TimeL2OrderedProductBudget

/-! Estimate the raw forcing of the same mass projection before
applying the fixed-order pressure bound. The time norm of the
coefficients is taken on their actual spatial multiplication maps. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Variational

set_option maxHeartbeats 13500000 in
theorem AcousticPressureSpatialData.norm_raw_word_le
    {T κ a R : ℝ} (hT : 0 < T) {n : ℕ} {ρ : ℝ → Space → ℝ}
    {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {H : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {B : Variables ℝ} {F : spaceFirstL2 T} (Y : AcousticPressureSpatialData T n κ ρ hρ H B F)
    {c γ : SpaceTime → ℝ} {v u f : SpaceTime → Space}
    (X U : List Space → TimeL2 T EnergySpace)
    (hX : HasTimeL2SpatialWeakDerivativesTo n X) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hX₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      (X [] t x).snd = weightedPressureBase a R v u f γ (t,x)) :
    let τ := timeMeasure T
    let Q (t : Icc (0:ℝ) T) (x : Space) := weightedKineticPressureFeedback a R c v (t,x)
    (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (Y.raw []) t x =
      weightedPressureBase a R v u f γ (t,x)+
        weightedPressureOperator a R c v (t,x) ((U [] t x).fst,(U [] t x).snd)) →
    ∀ (hQ : ∀ t, ContDiff ℝ ∞ (Q t)) (s : List Space → ℝ)
      (hs : ∀ t l x, ‖orderedDerivative l (Q t) x‖ ≤ s l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hQ t) s (hs t) l)) →
    ∀ (l : List Space), l.length ≤ n → ∀ g : TimeL2 T ℝ,
    (∀ᵐ t ∂τ, let r := projIcc 0 T hT.le t
      ‖spatialWeakCommutator (spatialOrderedMultiplier (hQ r) s (hs r))
        (fun d => U d t) l‖ ≤ ‖g t‖) →
    ‖Y.raw l‖ ≤ ‖acousticVectorL2‖*(‖X l‖+s []*‖U l‖+‖g‖) := by
  intro τ Q hRaw hQ s hs hCont l hl g hComm
  obtain ⟨W,_,hW,_⟩ := exists_timeL2_spatialJets_of_continuousMultiplier hT.le n Q hQ s hs hCont U hU
  let A (t : ℝ) := spatialOrderedMultiplier (hQ (projIcc 0 T hT.le t)) s (hs (projIcc 0 T hT.le t))
  let Z := X l+W l
  let P := acousticVectorL2.compLpL 2 τ
  let e := slabSpatialSlices T
  have hA (t : ℝ) : ‖A t []‖ ≤ s [] :=
    spatialOrderedMultiplier_norm_le _ _ _ []
  have hs₀ : 0 ≤ s [] := (norm_nonneg _).trans (hA 0)
  have hRep := Y.raw_leibniz_in_continuousKineticVariables (a := a) (R := R)
    hT X U hX hU hX₀ hRaw hQ s hs hCont l hl
  have hZ : e.symm (Y.raw l) = P Z := by
    apply Lp.ext
    filter_upwards [hRep,hW l hl,Lp.coeFn_add (X l) (W l),acousticVectorL2.coeFn_compLpL Z]
      with t hR hWt hZt hP
    change e.symm (Y.raw l) t = acousticVectorL2 (X l t)+
      acousticVectorL2 (A t [] (U l t))+
      acousticVectorL2 (spatialWeakCommutator (A t) (fun d => U d t) l) at hR
    change W l t = spatialWeakOrderedProduct (A t) (fun d => U d t) l at hWt
    change Z t = X l t+W l t at hZt
    change P Z t = acousticVectorL2 (Z t) at hP
    rw [hR,hP,hZt,hWt,spatialWeakOrderedProduct_eq]
    simp only [map_add,add_assoc]
  have hBound : ‖Z‖ ≤ ‖X l‖+s []*‖U l‖+‖g‖ := by
    apply norm_timeL2_add_orderedSpatialProduct_le_of_timeL2_commutator hs₀ l U (X l) Z g A
    filter_upwards [hW l hl,Lp.coeFn_add (X l) (W l),hComm] with t hw hz hc
    change Z t = X l t+W l t at hz
    change W l t = orderedJetProduct (A t) (fun d => U d t) l at hw
    exact ⟨hz.trans (congrArg (X l t + ·) hw),hA t,hc⟩
  calc
    ‖Y.raw l‖ = ‖P Z‖ := (e.symm.norm_map _).symm.trans (congrArg norm hZ)
    _ ≤ ‖acousticVectorL2‖*‖Z‖ := P.le_of_opNorm_le acousticVectorL2.norm_compLpL_le Z
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound (norm_nonneg _)

end ChaplyginBlowup.Acoustic
