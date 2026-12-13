import ChaplyginBlowup.AcousticTimeSubinterval
import ChaplyginBlowup.CoherentSpatialTraceJets

/-! Concatenation of the actual continuous spatial jets across a common
time endpoint. The spatial derivatives are glued at the same cut. -/

noncomputable section

open Set

namespace ChaplyginBlowup.TimeSobolev

set_option maxHeartbeats 6500000 in
/-- Two finite spatial trace families with agreeing endpoint jets have a
continuous concatenation with the prescribed family on each closed slab. -/
theorem exists_spatialWeakTraceJets_append
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) {m : ℕ}
    (X : List Space → Trace b (HilbertSpatialL2 E)) (Y : List Space → Trace d (HilbertSpatialL2 E))
    (hX : ∀ t, HasSpatialWeakDerivativesTo m (fun l => X l t))
    (hY : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t))
    (hMeet : ∀ l, X l (rightEndpoint hb) = Y l (leftEndpoint hd)) :
    ∃ Z : List Space → Trace (b+d) (HilbertSpatialL2 E),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
      (∀ l (t : Icc (0:ℝ) b), Z l (slabTimeEmbedding (a := 0) le_rfl
        (show 0+b ≤ b+d by rw [zero_add]; exact le_add_of_nonneg_right hd) t) = X l t) ∧
      ∀ l (s : Icc (0:ℝ) d), Z l (slabTimeEmbedding hb le_rfl s) = Y l s := by
  let I := Icc (0:ℝ) (b+d)
  let L (t : I) := projIcc 0 b hb (t : ℝ)
  let R (t : I) := projIcc 0 d hd ((t : ℝ)-b)
  have hLeft : Continuous L := continuous_projIcc.comp continuous_subtype_val
  have hRight : Continuous R := continuous_projIcc.comp (continuous_subtype_val.sub continuous_const)
  have hAtCut (t : I) (ht : (t : ℝ) = b) : L t = rightEndpoint hb ∧ R t = leftEndpoint hd := by
    constructor
    · change projIcc 0 b hb (t : ℝ) = _
      rw [ht]
      exact projIcc_of_mem hb (rightEndpoint hb).property
    · change projIcc 0 d hd ((t : ℝ)-b) = _
      rw [ht,sub_self]
      exact projIcc_of_mem hd (leftEndpoint hd).property
  let Z (l : List Space) : Trace (b+d) (HilbertSpatialL2 E) :=
    ⟨fun t => if (t : ℝ) ≤ b then X l (L t) else Y l (R t),
      ((X l).continuous.comp hLeft).if_le ((Y l).continuous.comp hRight)
        continuous_subtype_val continuous_const (fun t ht => by
          change X l (L t) = Y l (R t)
          rw [(hAtCut t ht).1,(hAtCut t ht).2,hMeet l])⟩
  refine ⟨Z,?_,?_,?_⟩
  · intro t l e hl
    by_cases ht : (t : ℝ) ≤ b
    · simpa only [Z,ContinuousMap.coe_mk,if_pos ht] using hX (L t) l e hl
    · simpa only [Z,ContinuousMap.coe_mk,if_neg ht] using hY (R t) l e hl
  · intro l t
    let p : I := slabTimeEmbedding (a := 0) le_rfl
      (show 0+b ≤ b+d by rw [zero_add]; exact le_add_of_nonneg_right hd) t
    have hp : (p : ℝ) = (t : ℝ) := zero_add _
    change (if (p : ℝ) ≤ b then X l (L p) else Y l (R p)) = X l t
    have hL : L p = t := by
      change projIcc 0 b hb (p : ℝ) = t
      rw [hp]
      exact projIcc_of_mem hb t.property
    have hpb : (p : ℝ) ≤ b := by rw [hp]; exact t.property.2
    rw [if_pos hpb,hL]
  · intro l s
    let p : I := slabTimeEmbedding hb le_rfl s
    have hp : (p : ℝ) = b+(s : ℝ) := rfl
    have hR : R p = s := by
      change projIcc 0 d hd ((p : ℝ)-b) = s
      rw [hp,add_sub_cancel_left]
      exact projIcc_of_mem hd s.property
    change (if (p : ℝ) ≤ b then X l (L p) else Y l (R p)) = Y l s
    by_cases hpb : (p : ℝ) ≤ b
    · have hCut : (p : ℝ) = b := le_antisymm hpb (by rw [hp]; exact le_add_of_nonneg_right s.property.1)
      rw [if_pos hpb,(hAtCut p hCut).1,hMeet l,← (hAtCut p hCut).2,hR]
    · rw [if_neg hpb,hR]

end ChaplyginBlowup.TimeSobolev
