import ChaplyginBlowup.SpatialMultiplierTraceProductTimeDerivative

/-! A fixed spatial multiplier preserves all strong time derivatives of
the same closed Sobolev path, as it acts term by term on its spatial jets. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9800000 in
theorem exists_fixedSpatialMultiplier_sobolevTimeLayers {T : ℝ} (hT : 0 ≤ T) (q : ℕ)
    (A : Space → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (B : List Space → ℝ) (hB : ∀ w x, ‖orderedDerivative w A x‖ ≤ B w)
    (U : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ i n t, HasSpatialWeakDerivativesTo n (fun w => U i w t))
    (hUt : ∀ (i : Fin q) w (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT (U i.castSucc w)) (U i.succ w t) (Icc 0 T) t) :
    ∃ V : Fin (q+1) → List Space → Trace T (HilbertSpatialL2 E),
      (∀ i n t, HasSpatialWeakDerivativesTo n (fun w => V i w t)) ∧
      (∀ i t, (V i [] t : Space → E) =ᵐ[volume] fun x => A x (U i [] t x)) ∧
      ∀ (i : Fin q) w (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT (V i.castSucc w)) (V i.succ w t) (Icc 0 T) t := by
  let P (w : List Space) := spatialOrderedMultiplier hA B hB w
  let M (w : List Space) : Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E) :=
    ContinuousMap.const _ (P w)
  let V (i : Fin (q+1)) := spatialMultiplierTraceProduct M (U i)
  have hStep (n : ℕ) (w : List Space) (e : Space) (_ : w.length < n)
      (t : Icc (0:ℝ) T) {u v : HilbertSpatialL2 E} (h : IsSpatialWeakDerivative e u v) :
      IsSpatialWeakDerivative e (M w t u) (M w t v+M (e::w) t u) :=
    h.spatialOrderedMultiplier hA B hB w
  have hV (i : Fin (q+1)) (n : ℕ) : ∀ t, HasSpatialWeakDerivativesTo n (fun w => V i w t) := by
    obtain ⟨Q,hQ,hQd⟩ := exists_spatialMultiplierTraceProduct M (U i) (hStep n) (hU i n)
    have he (w : List Space) : V i w = Q w := ContinuousMap.ext fun t => (hQ w t).symm
    simpa only [he] using hQd
  have hMem : MemLp A ⊤ (volume : Measure Space) :=
    memLp_top_of_bound hA.continuous.aestronglyMeasurable (B []) (Eventually.of_forall (hB []))
  have hV₀ (i : Fin (q+1)) (t : Icc (0:ℝ) T) :
      (V i [] t : Space → E) =ᵐ[volume] fun x => A x (U i [] t x) := by
    have he : V i [] t = P [] (U i [] t) := by
      simp [V,spatialMultiplierTraceProduct,derivativePartitions,M]
    rw [he,show P [] = spatialCoefficientL2 hMem from spatialOrderedMultiplier_nil hA B hB hMem]
    exact spatialCoefficientL2_ae hMem (U i [] t)
  refine ⟨V,hV,hV₀,?_⟩
  intro i w t
  let N (_ : List Space) : Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E) := 0
  have hM (l : List Space) : HasDerivWithinAt (traceExtension hT (M l)) (N l t) (Icc 0 T) t := by
    change HasDerivWithinAt (fun _ : ℝ => P l) 0 (Icc 0 T) t
    exact hasDerivWithinAt_const (t:ℝ) (Icc 0 T) (P l)
  have hN : spatialMultiplierTraceProduct N (U i.castSucc) w t = 0 := by
    change ((derivativePartitions w).map (fun p => N p.1 t (U i.castSucc p.2 t))).sum = 0
    simp [N]
  have h := spatialMultiplierTraceProduct_hasDerivWithinAt hT M N (U i.castSucc) (U i.succ) w t
    (fun l _ => hM l) (fun l _ => hUt i l t)
  rw [hN,add_zero] at h
  exact h

end ChaplyginBlowup.Acoustic
