import ChaplyginBlowup.AcousticContinuousSourceJets
import ChaplyginBlowup.TimeL2OrderedProductBudget

/-! The actual differentiated forcing obtained by adding the
    velocity coupling to the original weighted forcing. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 12500000 in
theorem exists_weightedAcousticExogenous_jets_with_wordBound {T a R : ℝ} (hT : 0 < T) (n : ℕ)
    {c γ f : SpaceTime → ℝ} {v u F : SpaceTime → Space}
    (hC : ∀ t ∈ Icc 0 T, ∀ x, c (t,x) ≠ 0)
    (U : List Space → TimeL2 T SpatialL2) (hU : HasTimeL2SpatialWeakDerivativesTo n U)
    (hU₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), U [] t x = u (t,x))
    (J : List Space → TimeL2 T EnergySpace) (hJ : HasTimeL2SpatialWeakDerivativesTo n J)
    (hJ₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      J [] t x = energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x))) :
    let τ := timeMeasure T
    let K (t : Icc (0:ℝ) T) (x : Space) := weightedVelocityAcousticSource a R c γ v (t,x)
    let V (l : List Space) := acousticVectorInsert.compLpL 2 τ (U l)
    ∀ (hK : ∀ t, ContDiff ℝ ∞ (K t)) (b : List Space → ℝ)
      (hb : ∀ t l x, ‖orderedDerivative l (K t) x‖ ≤ b l),
    (∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hK t) b (hb t) l)) →
    ∃ X : List Space → TimeL2 T EnergySpace, HasTimeL2SpatialWeakDerivativesTo n X ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), X [] t x = energyPairMap
        (c (t,x)^2*weightedScalarBase a R c f u (t,x),weightedPressureBase a R v u F γ (t,x))) ∧
      ∀ l : List Space, l.length ≤ n → ∀ g : TimeL2 T ℝ,
        (∀ᵐ t ∂τ, let s := projIcc 0 T hT.le t
          ‖spatialWeakCommutator (spatialOrderedMultiplier (hK s) b (hb s))
            (fun j => V j t) l‖ ≤ ‖g t‖) →
        ‖X l‖ ≤ ‖J l‖+b []*‖V l‖+‖g‖ := by
  intro τ K V hK b hb hCont
  obtain ⟨X,hX,hX₀,hSlices⟩ :=
    exists_weightedAcousticExogenous_jets_of_continuousMultiplier hT n hC U hU hU₀ J hJ hJ₀
      hK b hb hCont
  refine ⟨X,hX,hX₀,?_⟩
  intro l hl g hComm
  let A (t : ℝ) := spatialOrderedMultiplier
    (hK (projIcc 0 T hT.le t)) b (hb (projIcc 0 T hT.le t))
  have hA (t : ℝ) : ‖A t []‖ ≤ b [] := spatialOrderedMultiplier_norm_le _ _ _ []
  have hb₀ : 0 ≤ b [] := (norm_nonneg _).trans (hA 0)
  apply norm_timeL2_add_orderedSpatialProduct_le_of_timeL2_commutator hb₀ l V (J l) (X l) g A
  filter_upwards [hSlices l hl,hComm] with t hXl hCl
  exact ⟨hXl,hA t,hCl⟩

end ChaplyginBlowup.Acoustic
