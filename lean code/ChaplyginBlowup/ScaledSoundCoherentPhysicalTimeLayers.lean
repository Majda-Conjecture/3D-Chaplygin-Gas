import ChaplyginBlowup.ScaledSlabSobolevWordTrace

/-! High-order lifts of the same Carleman limit determine one array of
ordinary time derivatives and all actual spatial weak words. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 12500000 in
theorem scaledSlabSobolevWordTrace_eq_of_sameBase
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (q m n : ℕ)
    (U : scaledSlabSobolevGraph E hT.le hf q m) (V : scaledSlabSobolevGraph E hT.le hf q n)
    (h₀ : scaledSlabSobolevBaseTrace (E := E) hT.le hf q m U =
      scaledSlabSobolevBaseTrace (E := E) hT.le hf q n V) :
    ∀ (i : Fin (q+1)) (w : List Space), w.length ≤ m-i.val → w.length ≤ n-i.val →
      scaledSlabSobolevWordTrace (E := E) hT.le hf q m i w U =
        scaledSlabSobolevWordTrace (E := E) hT.le hf q n i w V := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro w hm hn
    apply ContinuousMap.ext
    intro t
    have hNil := congrArg (fun W : Trace T (HilbertSpatialL2 E) => W t)
      ((scaledSlabSobolevWordTrace_zero_nil hT.le hf q m U).trans
        (h₀.trans (scaledSlabSobolevWordTrace_zero_nil hT.le hf q n V).symm))
    exact (scaledSlabSobolevWordTrace_weak hT.le hf q m U 0 t).eq_of_base
      (scaledSlabSobolevWordTrace_weak hT.le hf q n V 0 t) hNil w hm hn
  | succ i ih =>
    intro w hm hn
    apply ContinuousMap.ext
    intro t
    have hU := scaledSlabSobolevWordTrace_hasDerivWithinAt hT.le hf q m U i w hm t
    have hV := scaledSlabSobolevWordTrace_hasDerivWithinAt hT.le hf q n V i w hn t
    have hPrev := ih w (hm.trans (Nat.sub_le_sub_left (Nat.le_succ i.val) m))
      (hn.trans (Nat.sub_le_sub_left (Nat.le_succ i.val) n))
    rw [hPrev] at hU
    have hUnique := uniqueDiffOn_Icc hT (t:ℝ) t.property
    exact (hU.derivWithin hUnique).symm.trans (hV.derivWithin hUnique)

set_option maxHeartbeats 14500000 in
theorem exists_allOrderTimeLayers_of_scaledSlabSobolevLifts
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (q b : ℕ)
    (base : Trace T (HilbertSpatialL2 E))
    (U : ∀ k, scaledSlabSobolevGraph E hT.le hf q (b+k))
    (h₀ : ∀ k, scaledSlabSobolevBaseTrace (E := E) hT.le hf q (b+k) (U k) = base) :
    ∃ W : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 E),
      W 0 [] = base ∧ (∀ i m t, HasSpatialWeakDerivativesTo m (fun w => W i w t)) ∧
      (∀ (i : Fin q) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (W i.castSucc w)) (W i.succ w t) (Icc 0 T) t) ∧
      ∀ k i w, w.length ≤ b+k-i.val →
        W i w = scaledSlabSobolevWordTrace (E := E) hT.le hf q (b+k) i w (U k) := by
  let W (i : Fin (q+1)) (w : List Space) :=
    scaledSlabSobolevWordTrace (E := E) hT.le hf q (b+(w.length+q)) i w (U (w.length+q))
  have hAgree (k : ℕ) (i : Fin (q+1)) (w : List Space) (hw : w.length ≤ b+k-i.val) :
      W i w = scaledSlabSobolevWordTrace (E := E) hT.le hf q (b+k) i w (U k) :=
    scaledSlabSobolevWordTrace_eq_of_sameBase hT hf q (b+(w.length+q)) (b+k)
      (U (w.length+q)) (U k) ((h₀ _).trans (h₀ _).symm) i w (by have := i.isLt; omega) hw
  refine ⟨W, (hAgree 0 0 [] (by simp)).trans
    ((scaledSlabSobolevWordTrace_zero_nil hT.le hf q (b+0) (U 0)).trans (h₀ 0)),?_,?_,hAgree⟩
  · intro i m t w e hw
    let k := w.length+q+1
    have hwi : w.length < b+k-i.val := by have := i.isLt; dsimp only [k]; omega
    have he : (e::w).length ≤ b+k-i.val := by simpa using hwi
    change IsSpatialWeakDerivative e (W i w t) (W i (e::w) t)
    rw [hAgree k i w hwi.le,hAgree k i (e::w) he]
    exact scaledSlabSobolevWordTrace_weak hT.le hf q (b+k) (U k) i t w e hwi
  · intro i w t
    let k := w.length+q
    have hLow : w.length ≤ b+k-i.castSucc.val := by have := i.isLt; dsimp only [k]; omega
    have hHigh : w.length ≤ b+k-i.succ.val := by have := i.isLt; dsimp only [k]; omega
    rw [hAgree k i.castSucc w hLow,hAgree k i.succ w hHigh]
    exact scaledSlabSobolevWordTrace_hasDerivWithinAt hT.le hf q (b+k) (U k) i w hHigh t

end ChaplyginBlowup.Acoustic
