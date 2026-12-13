import ChaplyginBlowup.TimeOperatorTrace
import ChaplyginBlowup.TimeClosedSubspace
import ChaplyginBlowup.SlabOperatorCalculus

/-! The genuine time graphs for the two directions of the Piola change of variables. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ}

set_option maxHeartbeats 1200000 in
/-- From the mass-scaled displacement to the fixed Piola subspace. -/
theorem exists_piolaTimeGraph (hT : 0 < T) (V : Submodule ℝ E) [CompleteSpace V]
    (P A : ℝ → E →L[ℝ] E) (hP : ContinuousOn P (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T))
    (hP' : ∀ t ∈ Ioo 0 T, HasDerivAt P (-(P t * A t)) t)
    (z : Graph T E) (hz : z ∈ H10 (E := E) T)
    (hDiv : ∀ᵐ t ∂timeMeasure T, P t (z.fst t) ∈ V) :
    ∃ η : Graph T V, η ∈ H10 (E := V) T ∧
      ∀ᵐ t ∂timeMeasure T,
        ((η.fst t : V) : E) = P t (z.fst t) ∧
        ((η.snd t : V) : E) = P t (z.snd t - A t (z.fst t)) := by
  let D (t : ℝ) := -(P t * A t)
  have hD : ContinuousOn D (Icc 0 T) := (hP.mul hA).neg
  obtain ⟨M, hM⟩ := exists_timeOperator_action P hP
  obtain ⟨N, hN⟩ := exists_timeOperator_action D hD
  let w := timeOperatorProductGraph M N z
  have hw : w ∈ H10 (E := E) T := timeOperatorProductGraph_mem_H10 hT P D hP hD hP' M N hM hN hz
  have hV : ∀ᵐ t ∂timeMeasure T, w.fst t ∈ V := by
    filter_upwards [hDiv, hM z.fst] with t ht hmt
    change M z.fst t ∈ V
    rw [hmt]
    exact ht
  obtain ⟨η, hη, hEq⟩ := exists_H10_submodule_graph hT V w hw hV
  have h₀ := V.subtypeL.coeFn_compLpL (p := 2) (μ := timeMeasure T) η.fst
  have h₁ := V.subtypeL.coeFn_compLpL (p := 2) (μ := timeMeasure T) η.snd
  rw [← mapGraph_fst T V.subtypeL η, hEq] at h₀
  rw [← mapGraph_snd T V.subtypeL η, hEq] at h₁
  refine ⟨η,hη,?_⟩
  filter_upwards [h₀, h₁, hM z.fst, hM z.snd, hN z.fst, Lp.coeFn_add (N z.fst) (M z.snd)]
    with t hT₀ hT₁ hm₀ hm₁ hn hSum
  change w.fst t = ((η.fst t : V) : E) at hT₀
  change w.snd t = ((η.snd t : V) : E) at hT₁
  change (N z.fst + M z.snd) t = N z.fst t + M z.snd t at hSum
  refine ⟨hT₀.symm.trans hm₀, hT₁.symm.trans ?_⟩
  change (N z.fst + M z.snd) t = P t (z.snd t - A t (z.fst t))
  rw [hSum, hn, hm₁, map_sub]
  simp only [D, neg_apply, mul_apply_eq_comp, sub_eq_add_neg, add_comm]

set_option maxHeartbeats 1100000 in
/-- Every test in the fixed Piola space gives an admissible inverse test. -/
theorem exists_inversePiolaTimeTest (hT : 0 < T) (V : Submodule ℝ E) [CompleteSpace V]
    (F P A : ℝ → E →L[ℝ] E) (hF : ContinuousOn F (Icc 0 T)) (hA : ContinuousOn A (Icc 0 T))
    (hF' : ∀ t ∈ Ioo 0 T, HasDerivAt F (A t * F t) t) (hPF : ∀ t ∈ Icc 0 T, P t * F t = 1)
    (θ : Graph T V) (hθ : θ ∈ H10 (E := V) T) :
    ∃ w : Graph T E, w ∈ H10 (E := E) T ∧
      ∀ᵐ t ∂timeMeasure T, P t (w.fst t) ∈ V ∧
        w.fst t = F t (θ.fst t : V) ∧
        w.snd t = A t (F t (θ.fst t : V)) + F t (θ.snd t : V) := by
  let D (t : ℝ) := A t * F t
  have hD : ContinuousOn D (Icc 0 T) := hA.mul hF
  obtain ⟨M,hM⟩ := exists_timeOperator_action F hF
  obtain ⟨N,hN⟩ := exists_timeOperator_action D hD
  let q := mapGraph T V.subtypeL θ
  let w := timeOperatorProductGraph M N q
  refine ⟨w, timeOperatorProductGraph_mem_H10 hT F D hF hD hF' M N hM hN
    (mapGraph_mem_H10 T V.subtypeL hθ), ?_⟩
  have h₀ := V.subtypeL.coeFn_compLpL (p := 2) (μ := timeMeasure T) θ.fst
  have h₁ := V.subtypeL.coeFn_compLpL (p := 2) (μ := timeMeasure T) θ.snd
  rw [← mapGraph_fst T V.subtypeL θ] at h₀
  rw [← mapGraph_snd T V.subtypeL θ] at h₁
  filter_upwards [h₀,h₁,hM q.fst,hM q.snd,hN q.fst, Lp.coeFn_add (N q.fst) (M q.snd),
    ae_restrict_mem measurableSet_Ioc] with t hT₀ hT₁ hm₀ hm₁ hn hSum ht
  change q.fst t = ((θ.fst t : V) : E) at hT₀
  change q.snd t = ((θ.snd t : V) : E) at hT₁
  change (N q.fst + M q.snd) t = N q.fst t + M q.snd t at hSum
  have hv : w.fst t = F t (θ.fst t : V) := hm₀.trans (congrArg (F t) hT₀)
  have hp : P t (w.fst t) = ((θ.fst t : V) : E) := by
    rw [hv]
    change (P t * F t) (θ.fst t : V) = _
    rw [hPF t (Ioc_subset_Icc_self ht), one_apply_eq_self]
  refine ⟨hp.symm ▸ (θ.fst t).property, hv, ?_⟩
  change (N q.fst + M q.snd) t = _
  rw [hSum, hn, hm₁, hT₀, hT₁]
  rfl

end ChaplyginBlowup.TimeSobolev
