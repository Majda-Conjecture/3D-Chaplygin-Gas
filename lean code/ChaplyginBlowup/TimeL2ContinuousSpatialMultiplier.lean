import ChaplyginBlowup.TimeL2LocalSpatialMultiplier

/-! Continuous time dependence in the bounded spatial coefficient norm
is enough for the finite weak spatial product. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 2300000 in
theorem continuous_spatialOrderedMultiplier_of_spatialModulus {T : ℝ}
    (A : Icc (0:ℝ) T → Space → E →L[ℝ] E)
    (hA : ∀ t, ContDiff ℝ ∞ (A t)) (b : List Space → ℝ)
    (hb : ∀ t l x, ‖orderedDerivative l (A t) x‖ ≤ b l) (l : List Space)
    (hMod : ∀ s, ∀ ε > 0, ∃ δ > 0, ∀ t, dist t s < δ → ∀ᵐ x ∂(volume : Measure Space),
      ‖orderedDerivative l (A t) x-orderedDerivative l (A s) x‖ ≤ ε) :
    Continuous (fun t => spatialOrderedMultiplier (hA t) b (hb t) l) := by
  let K (t : Icc (0:ℝ) T) := orderedDerivative l (A t)
  have hK (t : Icc (0:ℝ) T) : MemLp (K t) ⊤ (volume : Measure Space) :=
    memLp_top_of_bound
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hA t).contDiffOn)).continuous.aestronglyMeasurable
      (b l) (Eventually.of_forall (hb t l))
  let F (t : Icc (0:ℝ) T) := spatialCoefficientL2 (hK t)
  change Continuous F
  refine (Metric.continuous_iff (f := F)).2 ?_
  intro s ε hε
  obtain ⟨δ,hδ,hSmall⟩ := hMod s (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun t ht => ?_⟩
  rw [dist_eq_norm (F t) (F s)]
  change ‖spatialCoefficientL2 (hK t)-spatialCoefficientL2 (hK s)‖ < ε
  rw [← spatialCoefficientL2_sub (hK t) (hK s)]
  exact (spatialCoefficientL2_norm_le _ (half_pos hε).le (hSmall t ht)).trans_lt (half_lt_self hε)

set_option maxHeartbeats 14500000 in
theorem exists_timeL2_spatialJets_of_continuousMultiplier
    {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    (K : Icc (0:ℝ) T → Space → E →L[ℝ] E) (hK : ∀ t, ContDiff ℝ ∞ (K t))
    (b : List Space → ℝ) (hb : ∀ t l x, ‖orderedDerivative l (K t) x‖ ≤ b l)
    (hCont : ∀ l : List Space, l.length ≤ n →
      Continuous (fun t => spatialOrderedMultiplier (hK t) b (hb t) l))
    (U : List Space → TimeL2 T (HilbertSpatialL2 E))
    (hU : HasTimeL2SpatialWeakDerivativesTo n U) :
    ∃ V : List Space → TimeL2 T (HilbertSpatialL2 E),
      HasTimeL2SpatialWeakDerivativesTo n V ∧
      (∀ l : List Space, l.length ≤ n → ∀ᵐ t ∂timeMeasure T,
        let s := projIcc 0 T hT t
        V l t = orderedJetProduct (spatialOrderedMultiplier (hK s) b (hb s)) (fun j => U j t) l) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        V [] t x = K (projIcc 0 T hT t) x (U [] t x) := by
  classical
  let τ := timeMeasure T
  let P (l : List Space) (s : Icc (0:ℝ) T) :=
    if l.length ≤ n then spatialOrderedMultiplier (hK s) b (hb s) l else 0
  have hP (l : List Space) : Continuous (P l) := by
    by_cases hl : l.length ≤ n
    · simpa only [P,if_pos hl] using hCont l hl
    · simpa only [P,if_neg hl] using
        (continuous_const : Continuous (fun _ : Icc (0:ℝ) T => (0:HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 E)))
  let A (t : ℝ) (l : List Space) := P l (projIcc 0 T hT t)
  choose M hM using fun l =>
    exists_timeOperator_action (G := HilbertSpatialL2 E) (H := HilbertSpatialL2 E) (T := T) (fun t => A t l)
    (((hP l).comp continuous_projIcc).continuousOn)
  let B (j : List Space × List Space) := M j.1 (U j.2)
  let V (l : List Space) := ((derivativePartitions l).map B).sum
  have hB (j : List Space × List Space) : ∀ᵐ t ∂τ, B j t = A t j.1 (U j.2 t) :=
    hM j.1 (U j.2)
  have hSum (s : List (List Space × List Space)) : ∀ᵐ t ∂τ,
      (s.map B).sum t = (s.map fun j => A t j.1 (U j.2 t)).sum := by
    induction s with
    | nil =>
      simp only [List.map_nil,List.sum_nil]
      exact (Lp.coeFn_zero (HilbertSpatialL2 E) 2 τ).mono fun t ht => by
        simpa only [Pi.zero_apply] using ht
    | cons j s ih =>
      simp only [List.map_cons,List.sum_cons]
      filter_upwards [Lp.coeFn_add (B j) (s.map B).sum,hB j,ih] with t h₁ h₂ h₃
      rw [show (B j+(s.map B).sum) t = B j t+(s.map B).sum t from h₁,h₂,h₃]
  have hSlice (l : List Space) : ∀ᵐ t ∂τ,
      V l t = orderedJetProduct (A t) (fun j => U j t) l := hSum (derivativePartitions l)
  have hAt (t : ℝ) (l : List Space) (hl : l.length ≤ n) :
      A t l = spatialOrderedMultiplier (hK (projIcc 0 T hT t)) b (hb (projIcc 0 T hT t)) l := if_pos hl
  have hRep (l : List Space) (hl : l.length ≤ n) : ∀ᵐ t ∂τ, let s := projIcc 0 T hT t
      V l t = orderedJetProduct (spatialOrderedMultiplier (hK s) b (hb s)) (fun j => U j t) l := by
    filter_upwards [hSlice l] with t ht
    let s := projIcc 0 T hT t
    change V l t = orderedJetProduct (spatialOrderedMultiplier (hK s) b (hb s)) (fun j => U j t) l
    rw [ht]
    unfold orderedJetProduct
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    have hLen := derivativePartitions_length hj
    rw [hAt t j.1 (by omega)]
  refine ⟨V,?_,hRep,?_⟩
  · intro l e hl
    let I := (derivativePartitions l).toFinset
    have hU₁ : ∀ᵐ t ∂τ, ∀ p ∈ I, IsSpatialWeakDerivative e (U p.2 t) (U (e::p.2) t) := by
      apply I.eventually_all.mpr
      intro p hp
      have hLen := derivativePartitions_length (List.mem_toFinset.mp hp)
      exact hU p.2 e (by omega)
    filter_upwards [hSlice l,hSlice (e::l),hU₁] with t h₁ h₂ h₃
    rw [h₁,h₂]
    apply orderedJetProduct_weakDerivative (A t) (fun j => U j t) l e e
    intro p hp
    have hpLength := derivativePartitions_length hp
    have hNext : (e::p.1).length ≤ n := by simp only [List.length_cons]; omega
    rw [hAt t p.1 (by omega),hAt t (e::p.1) hNext,add_comm]
    exact (h₃ p (List.mem_toFinset.mpr hp)).spatialOrderedMultiplier
      (hK (projIcc 0 T hT t)) b (hb (projIcc 0 T hT t)) p.1
  · filter_upwards [hRep [] (Nat.zero_le n)] with t ht
    let s := projIcc 0 T hT t
    have hMem : MemLp (K s) ⊤ (volume : Measure Space) :=
      memLp_top_of_bound (hK s).continuous.aestronglyMeasurable (b [])
        (Eventually.of_forall (hb s []))
    change V [] t = orderedJetProduct (spatialOrderedMultiplier (hK s) b (hb s)) (fun j => U j t) [] at ht
    rw [orderedJetProduct_nil,spatialOrderedMultiplier_nil (hK s) b (hb s) hMem] at ht
    rw [ht]
    exact spatialCoefficientL2_ae hMem (U [] t)

end ChaplyginBlowup.Acoustic
