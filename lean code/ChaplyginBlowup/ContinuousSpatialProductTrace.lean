import ChaplyginBlowup.TimeL2ContinuousSpatialMultiplier
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.AcousticJacobiBesselTraceJets

/-! A continuous spatial multiplier acts on the actual displacement
and velocity traces and preserves their finite spatial weak derivatives. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.TimeSobolev

set_option maxHeartbeats 10300000 in
theorem exists_trace_spatialJets_of_continuousMultiplier {T : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (A : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l)
    (hCont : ∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hA t) b (hb t) l))
    (U : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ t, HasSpatialWeakDerivativesTo n (fun l => U l t)) :
    ∃ V : List Space → Trace T (HilbertSpatialL2 E),
      (∀ t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
      (∀ t, ∀ᵐ x ∂(volume : Measure Space), V [] t x = A t x (U [] t x)) ∧
      ∀ (l : List Space), l.length ≤ n → ∀ t,
        let K := spatialOrderedMultiplier (hA t) b (hb t)
        V l t = K [] (U l t)+spatialWeakCommutator K (fun j => U j t) l := by
  let L2 := HilbertSpatialL2 E
  let K (l : List Space) : Trace T (L2 →L[ℝ] L2) :=
    if hl : l.length ≤ n then ⟨_,hCont l hl⟩ else 0
  have hK (l : List Space) (hl : l.length ≤ n) (t : Icc (0:ℝ) T) :
      K l t = spatialOrderedMultiplier (hA t) b (hb t) l := by
    simp only [K,dif_pos hl,ContinuousMap.coe_mk]
  let V (l : List Space) : Trace T L2 :=
    ⟨fun t => spatialWeakOrderedProduct (fun j => K j t) (fun j => U j t) l,
      Acoustic.continuous_spatialWeakOrderedProduct K U l⟩
  have hVal (l : List Space) (hl : l.length ≤ n) (t : Icc (0:ℝ) T) :
      V l t = spatialWeakOrderedProduct (spatialOrderedMultiplier (hA t) b (hb t)) (fun j => U j t) l := by
    change ((derivativePartitions l).map (fun p => K p.1 t (U p.2 t))).sum = _
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hLen := derivativePartitions_length hp
    rw [hK p.1 (by omega)]
  refine ⟨V,?_,?_,?_⟩
  · intro t l d hl
    change IsSpatialWeakDerivative d (V l t) (V (d::l) t)
    rw [hVal l hl.le t,hVal (d::l) hl t]
    apply spatialWeakOrderedProduct_hasDerivative
    intro k j hj
    exact (hU t j d (hj.trans_lt hl)).spatialOrderedMultiplier (hA t) b (hb t) k
  · intro t
    rw [hVal [] (Nat.zero_le _) t,spatialWeakOrderedProduct_nil]
    exact spatialCoefficientL2_ae _ _
  · intro l hl t
    rw [hVal l hl t,spatialWeakOrderedProduct_eq]

end ChaplyginBlowup.TimeSobolev
