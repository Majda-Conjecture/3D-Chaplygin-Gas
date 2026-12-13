import ChaplyginBlowup.OrderedSpatialCoefficient
import ChaplyginBlowup.TimeL2OrderedSpatialProduct
import ChaplyginBlowup.TimeStrongMultiplication

/-! An actual local coefficient multiplier preserves finite spatial
weak derivatives on a closed time slab, with its exact Leibniz formula. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1400000 in
theorem exists_timeL2_spatialJets_of_localMultiplier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (K : Icc (0:ℝ) T → Space → E →L[ℝ] E) (hK : ∀ t, ContDiff ℝ ∞ (K t))
    (b : List Space → ℝ) (L : List Space → ℝ≥0)
    (hb : ∀ t l x, ‖orderedDerivative l (K t) x‖ ≤ b l)
    (hL : ∀ l t s x, ‖orderedDerivative l (K t) x-orderedDerivative l (K s) x‖ ≤ L l*dist t s)
    (U : List Space → TimeL2 T (HilbertSpatialL2 E)) (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    ∃ D : List Space → TimeL2 T (HilbertSpatialL2 E), HasTimeL2SpatialWeakDerivativesTo n D ∧
      (∀ l, ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT t
        D l t = orderedJetProduct (spatialOrderedMultiplier (hK s) b (hb s)) (fun j => U j t) l) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        D [] t x = K (projIcc 0 T hT t) x (U [] t x) := by
  let I := Icc (0:ℝ) T
  let τ := timeMeasure T
  let B (l : List Space) : ContinuousMap I (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E) :=
    spatialOrderedMultiplierTrace K hK b hb l (L l) (hL l)
  let A (t : ℝ) (l : List Space) : HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E :=
    B l (projIcc 0 T hT t)
  have hAc (l : List Space) : Continuous (fun t => A t l) :=
    (B l).continuous.comp continuous_projIcc
  have hB_eval (s : I) (l : List Space) : B l s = spatialOrderedMultiplier (hK s) b (hb s) l := rfl
  choose M hM using fun l : List Space =>
    exists_timeOperator_action (G := HilbertSpatialL2 E) (H := HilbertSpatialL2 E)
      (T := T) (fun t => A t l) (hAc l).continuousOn
  have hBt (t : I) (l : List Space) :
      A t l = spatialOrderedMultiplier (hK t) b (hb t) l := by
    have hp : projIcc 0 T hT t = t := projIcc_of_mem hT t.property
    change B l (projIcc 0 T hT t) = _
    rw [hp,hB_eval]
  have hA (t : ℝ) (ht : t ∈ I) (l : List Space) (e : Space) {y z : HilbertSpatialL2 E}
      (h : IsSpatialWeakDerivative e y z) :
      IsSpatialWeakDerivative e (A t l y) (A t (e::l) y+A t l z) := by
    let s : I := ⟨t,ht⟩
    rw [hBt s l,hBt s (e::l),add_comm]
    exact h.spatialOrderedMultiplier (hK s) b (hb s) l
  have hProduct := exists_timeL2_orderedSpatialProduct n A M hM hA U hU
  rcases hProduct with ⟨D,_,hVal,hD⟩
  have hRep (l : List Space) : ∀ᵐ t ∂τ, let s := projIcc 0 T hT t
      D l t = orderedJetProduct (spatialOrderedMultiplier (hK s) b (hb s)) (fun j => U j t) l := by
    filter_upwards [hVal l] with t ht
    let s := projIcc 0 T hT t
    change D l t = orderedJetProduct (fun j => B j s) (fun j => U j t) l at ht
    simpa only [hB_eval] using ht
  refine ⟨D,hD,hRep,?_⟩
  filter_upwards [hRep []] with t ht
  let s := projIcc 0 T hT t
  have hMem : MemLp (K s) ∞ (volume : Measure Space) :=
    memLp_top_of_bound (hK s).continuous.aestronglyMeasurable (b [])
      (Eventually.of_forall fun x => hb s [] x)
  change D [] t = orderedJetProduct (spatialOrderedMultiplier (hK s) b (hb s)) (fun j => U j t) [] at ht
  rw [orderedJetProduct_nil,spatialOrderedMultiplier_nil (hK s) b (hb s) hMem] at ht
  rw [ht]
  exact spatialCoefficientL2_ae hMem (U [] t)

end ChaplyginBlowup.Acoustic
