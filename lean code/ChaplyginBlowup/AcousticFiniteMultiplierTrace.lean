import ChaplyginBlowup.SpatialCoefficientTraceContinuity

/-! Actual multiplier traces and their weak product rule use only the
bounded spatial coefficient derivatives through the requested finite order. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 8000000 in
/-- Construct time-continuous multiplication operators from a finite family
of bounded coefficient derivatives. No bounds beyond `n` are used. -/
theorem exists_finite_spatialMultiplierTrace
    {T : ℝ} {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hK : ∀ t, ContDiff ℝ ∞ (K t))
    (hJets : HasContinuousBoundedSpatialDerivativesTo n K) :
    ∃ M : List Space → Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E),
      (∀ l : List Space, l.length ≤ n → ∀ t u,
        (M l t u : Space → E) =ᵐ[volume] fun x => orderedDerivative l (K t) x (u x)) ∧
      (∀ l e, l.length < n → ∀ t {u v : HilbertSpatialL2 E},
        IsSpatialWeakDerivative e u v →
        IsSpatialWeakDerivative e (M l t u) (M l t v+M (e::l) t u)) := by
  classical
  have hMem (l : List Space) (hl : l.length ≤ n) (t : Icc (0:ℝ) T) :
      MemLp (orderedDerivative l (K t)) ∞ (volume : Measure Space) := by
    obtain ⟨F,_,hF⟩ := hJets l hl
    apply memLp_top_of_bound
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hK t).contDiffOn)).continuous.aestronglyMeasurable
      ‖F t‖
    refine Eventually.of_forall fun x => ?_
    rw [← hF t x]
    exact (F t).norm_coe_le_norm x
  let A (l : List Space) (t : Icc (0:ℝ) T) :=
    if hl : l.length ≤ n then spatialCoefficientL2 (hMem l hl t) else 0
  have hA (l : List Space) : Continuous (A l) := by
    by_cases hl : l.length ≤ n
    · change Continuous (fun t => if _ : l.length ≤ n then spatialCoefficientL2 (hMem l hl t) else 0)
      simp only [dif_pos hl]
      obtain ⟨F,hF,hRep⟩ := hJets l hl
      refine (Metric.continuous_iff (f := fun t : Icc (0:ℝ) T =>
        spatialCoefficientL2 (hMem l hl t))).2 ?_
      intro s ε hε
      have hAt : ContinuousAt F s := hF.continuousAt
      obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hAt (ε/2) (half_pos hε)
      refine ⟨δ,hδ,fun t ht => ?_⟩
      rw [dist_eq_norm (spatialCoefficientL2 (hMem l hl t))
        (spatialCoefficientL2 (hMem l hl s)),← spatialCoefficientL2_sub]
      apply lt_of_le_of_lt (spatialCoefficientL2_norm_le _ (half_pos hε).le ?_) (half_lt_self hε)
      refine Eventually.of_forall fun x => ?_
      change ‖orderedDerivative l (K t) x-orderedDerivative l (K s) x‖ ≤ ε/2
      rw [← hRep t x,← hRep s x,← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist (f := F t) (g := F s) x).trans (hNear ht).le
    · simpa only [A,dif_neg hl] using
        (continuous_const : Continuous (fun _ : Icc (0:ℝ) T =>
          (0 : HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E)))
  let M (l : List Space) : Trace T (HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E) := ⟨A l,hA l⟩
  have hM (l : List Space) (hl : l.length ≤ n) (t : Icc (0:ℝ) T) :
      M l t = spatialCoefficientL2 (hMem l hl t) := by
    simp only [M,ContinuousMap.coe_mk,A,dif_pos hl]
  refine ⟨M,?_,?_⟩
  · intro l hl t u
    rw [hM l hl t]
    exact spatialCoefficientL2_ae (hMem l hl t) u
  · intro l e hl t u v h
    have he : (e::l).length ≤ n := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    rw [hM l hl.le t,hM (e::l) he t]
    have hC : ContDiff ℝ 1 (orderedDerivative l (K t)) :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hK t).contDiffOn)).of_le (by simp)
    have hBound (i : Fin 3) : ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖orderedDerivative (axis i::l) (K t) x‖ ≤ C := by
      obtain ⟨F,_,hF⟩ := hJets (axis i::l) (by simpa only [List.length_cons,Nat.succ_le_iff] using hl)
      refine ⟨‖F t‖,norm_nonneg _,fun x => ?_⟩
      rw [← hF t x]
      exact (F t).norm_coe_le_norm x
    choose C hC₀ hCb using hBound
    have hD : 0 ≤ ∑ i : Fin 3, C i := Finset.sum_nonneg fun i _ => hC₀ i
    have hNorm (x : Space) : ‖fderiv ℝ (orderedDerivative l (K t)) x‖ ≤ ∑ i : Fin 3, C i :=
      (opNorm_le_sum_axis _).trans (Finset.sum_le_sum fun i _ => hCb i x)
    exact h.coefficient_of_successor (hMem l hl.le t) (hMem (e::l) he t) hC hD hNorm rfl

end ChaplyginBlowup.Acoustic
