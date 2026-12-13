import ChaplyginBlowup.TimeSpatialTraceAppend

/-! Match adjacent traces at exactly the finite spatial orders available. -/

noncomputable section

open Set

namespace ChaplyginBlowup.TimeSobolev

set_option maxHeartbeats 3600000 in
theorem exists_spatialWeakTraceJets_append_of_order
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {b d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) {m : ℕ}
    (X : List Space → Trace b (HilbertSpatialL2 E)) (Y : List Space → Trace d (HilbertSpatialL2 E))
    (hX : ∀ t, HasSpatialWeakDerivativesTo m (fun l => X l t))
    (hY : ∀ t, HasSpatialWeakDerivativesTo m (fun l => Y l t))
    (hMeet : ∀ l : List Space, l.length ≤ m → X l (rightEndpoint hb) = Y l (leftEndpoint hd)) :
    ∃ Z : List Space → Trace (b+d) (HilbertSpatialL2 E),
      (∀ t, HasSpatialWeakDerivativesTo m (fun l => Z l t)) ∧
      (∀ l : List Space, l.length ≤ m → ∀ t : Icc (0:ℝ) b, Z l (slabTimeEmbedding (a := 0) le_rfl
        (show 0+b ≤ b+d by rw [zero_add]; exact le_add_of_nonneg_right hd) t) = X l t) ∧
      ∀ l : List Space, l.length ≤ m → ∀ s : Icc (0:ℝ) d, Z l (slabTimeEmbedding hb le_rfl s) = Y l s := by
  let X₀ (l : List Space) := if l.length ≤ m then X l else 0
  let Y₀ (l : List Space) := if l.length ≤ m then Y l else 0
  have hX₀ (t : Icc (0:ℝ) b) : HasSpatialWeakDerivativesTo m (fun l => X₀ l t) := by
    intro l e hl
    change IsSpatialWeakDerivative e (X₀ l t) (X₀ (e::l) t)
    have hn : (e::l).length ≤ m := Nat.succ_le_of_lt hl
    rw [show X₀ l = X l from if_pos hl.le,show X₀ (e::l) = X (e::l) from if_pos hn]
    exact hX t l e hl
  have hY₀ (t : Icc (0:ℝ) d) : HasSpatialWeakDerivativesTo m (fun l => Y₀ l t) := by
    intro l e hl
    change IsSpatialWeakDerivative e (Y₀ l t) (Y₀ (e::l) t)
    have hn : (e::l).length ≤ m := Nat.succ_le_of_lt hl
    rw [show Y₀ l = Y l from if_pos hl.le,show Y₀ (e::l) = Y (e::l) from if_pos hn]
    exact hY t l e hl
  have hMeet₀ (l : List Space) : X₀ l (rightEndpoint hb) = Y₀ l (leftEndpoint hd) := by
    by_cases hl : l.length ≤ m
    · simpa only [X₀,Y₀,if_pos hl] using hMeet l hl
    · simp only [X₀,Y₀,if_neg hl,ContinuousMap.zero_apply]
  obtain ⟨Z,hZ,hL,hR⟩ := exists_spatialWeakTraceJets_append hb hd X₀ Y₀ hX₀ hY₀ hMeet₀
  refine ⟨Z,hZ,?_,?_⟩
  · intro l hl t
    simpa only [X₀,if_pos hl] using hL l t
  · intro l hl s
    simpa only [Y₀,if_pos hl] using hR l s

end ChaplyginBlowup.TimeSobolev
