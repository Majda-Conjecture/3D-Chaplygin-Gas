import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.PiolaCoefficientPerturbationJets
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Jointly continuous fields with one compact spatial support give
continuous time paths in the physical supremum norm. -/

noncomputable section

open Set
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_compactSlab_boundedTrace {T : ℝ} {K : Set Space}
    (hK : IsCompact K) {F : ℝ × Space → E}
    (hF : ContinuousOn F (Icc 0 T ×ˢ (univ : Set Space)))
    (hSupp : ∀ t ∈ Icc 0 T, ∀ x ∉ K, F (t,x) = 0) :
    ∃ U : Trace T (Space →ᵇ E), ∀ t x, U t x = F (t,x) := by
  let I := Icc (0:ℝ) T
  have hSub : I ×ˢ K ⊆ I ×ˢ (univ : Set Space) := prod_mono Subset.rfl (subset_univ _)
  have hC := hF.mono hSub
  have hKc : IsCompact (I ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨B,hB⟩ := (hKc.image_of_continuousOn hC.norm).bddAbove
  have hUniform (t : I) (x : Space) : ‖F (t,x)‖ ≤ max 0 B := by
    by_cases hx : x ∈ K
    · exact (hB ⟨(t,x),⟨t.property,hx⟩,rfl⟩).trans (le_max_right _ _)
    · rw [hSupp t t.property x hx,norm_zero]
      exact le_max_left _ _
  have hSlice (t : I) : Continuous (fun x : Space => F (t,x)) :=
    continuousOn_univ.mp (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  let U (t : I) : Space →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => F (t,x)) (hSlice t) (max 0 B) (hUniform t)
  refine ⟨⟨U,?_⟩,fun _ _ => rfl⟩
  refine Metric.continuous_iff.2 fun t ε hε => ?_
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hC) (ε/2) (half_pos hε)
  refine ⟨δ,hδ,fun s hs => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  refine (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x => ?_
  change dist (F (s,x)) (F (t,x)) ≤ ε/2
  by_cases hx : x ∈ K
  · exact (hMod (s,x) ⟨s.property,hx⟩ (t,x) ⟨t.property,hx⟩
      (by simpa only [dist_prod_same_right,Subtype.dist_eq] using hs)).le
  · rw [hSupp s s.property x hx,hSupp t t.property x hx,dist_self]
    exact (half_pos hε).le

set_option maxHeartbeats 9000000 in
theorem exists_compactSlab_orderedBoundedTraces {T : ℝ} (hT : 0 < T) {K : Set Space}
    (hK : IsCompact K) {F : ℝ × Space → E}
    (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set Space)))
    (hSupp : ∀ t ∈ Icc 0 T, ∀ x ∉ K, F (t,x) = 0) :
    ∃ U : List Space → Trace T (Space →ᵇ E),
      ∀ l t x, U l t x = orderedDerivative l (fun y => F (t,y)) x := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hPath (l : List Space) :
      ∃ U : Trace T (Space →ᵇ E), ∀ t x, U t x = orderedDerivative l (fun y => F (t,y)) x := by
    let P := orderedDerivativeWithin S (l.map fun d => ((0:ℝ),d)) F
    have hP : ContDiffOn ℝ ∞ P S := orderedDerivativeWithin_contDiffOn hUnique hF _
    have hRead (t : I) (x : Space) : P (t,x) = orderedDerivative l (fun y => F (t,y)) x :=
      orderedDerivativeWithin_spaceSlice (uniqueDiffOn_Icc hT) hF t.property l x
    have hOut (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : P (t,x) = 0 := by
      have hZ : EqOn (fun y => F (t,y)) (fun _ => (0:E)) Kᶜ := fun y hy => hSupp t ht y hy
      rw [show P (t,x) = _ from hRead ⟨t,ht⟩ x,
        orderedDerivative_congr hK.isClosed.isOpen_compl _ hZ hx]
      cases l with
      | nil => rfl
      | cons d l =>
        rw [Acoustic.orderedDerivative_const_nonempty (0:E) _ (by simp)]
        rfl
    obtain ⟨V,hV⟩ := exists_compactSlab_boundedTrace hK hP.continuousOn hOut
    exact ⟨V,fun t x => (hV t x).trans (hRead t x)⟩
  choose U hU using hPath
  exact ⟨U,hU⟩

end ChaplyginBlowup.Seed
