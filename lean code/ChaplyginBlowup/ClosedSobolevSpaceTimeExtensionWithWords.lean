import ChaplyginBlowup.SmoothFourierCoefficientWords
import ChaplyginBlowup.ClosedTimeSecondOrderExtension
import ChaplyginBlowup.ClosedSobolevSpaceTimeRegularity

/-! Extend the actual spatial Sobolev representatives in time. The value
and first two time jets on the closed slab are kept, and spatial
qualifications follow from the same finite weak derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped BoundedContinuousFunction ContDiff Topology

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private abbrev WordPaths (E : Type*) [NormedAddCommGroup E] := List Space → ℝ → Space →ᵇ E

private def wordSpatialDerivative (F : WordPaths E) (l : List Space) (t : ℝ) (x : Space) :
    Space →L[ℝ] E :=
  ∑ i : Fin 3, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (F (axis i::l) t x)

private def jointWordDerivative (F V : WordPaths E) (l : List Space) (z : SpaceTime) :
    SpaceTime →L[ℝ] E :=
  (fst ℝ ℝ Space).smulRight (V l z.1 z.2) +
    ∑ i : Fin 3, ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (snd ℝ ℝ Space)).smulRight
      (F (axis i::l) z.1 z.2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem continuous_wordEvaluation (F : WordPaths E) (hF : ∀ l, Continuous (F l)) (l : List Space) :
    Continuous (fun z : SpaceTime => F l z.1 z.2) :=
  continuous_eval.comp (((hF l).comp continuous_fst).prodMk continuous_snd)

omit [CompleteSpace E] in
private theorem hasFDerivAt_jointWord_of_time_and_space (F V : WordPaths E)
    (hV : ∀ l, Continuous (V l)) (ht : ∀ l t, HasDerivAt (F l) (V l t) t)
    (hx : ∀ l t x, HasFDerivAt (F l t : Space → E) (wordSpatialDerivative F l t x) x)
    (l : List Space) (z : SpaceTime) :
    HasFDerivAt (fun y : SpaceTime => F l y.1 y.2) (jointWordDerivative F V l z) z := by
  have hTime (t : ℝ) (_ : t ∈ (univ : Set ℝ)) (x : Space) :
      HasDerivWithinAt (fun s => F l s x) (V l t x) univ t := by
    let ev : (Space →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ x
    have h := ev.hasFDerivAt.comp_hasDerivAt t (ht l t)
    exact h.hasDerivWithinAt
  have hd := hasFDerivWithinAt_of_time_and_space (convex_univ (𝕜 := ℝ) (E := ℝ))
    (continuous_wordEvaluation V hV l).continuousOn hTime (mem_univ z.1) (hx l z.1 z.2)
  have he : jointWordDerivative F V l z = (fst ℝ ℝ Space).smulRight (V l z.1 z.2) +
      (wordSpatialDerivative F l z.1 z.2).comp (snd ℝ ℝ Space) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [jointWordDerivative,wordSpatialDerivative,add_apply,sum_apply,smulRight_apply,comp_apply]
  rw [he]
  exact hd.hasFDerivAt (by simp)

omit [CompleteSpace E] in
private theorem contDiffOne_jointWord_of_time_and_space (F V : WordPaths E)
    (hF : ∀ l, Continuous (F l)) (hV : ∀ l, Continuous (V l))
    (ht : ∀ l t, HasDerivAt (F l) (V l t) t)
    (hx : ∀ l t x, HasFDerivAt (F l t : Space → E) (wordSpatialDerivative F l t x) x)
    (l : List Space) : ContDiff ℝ 1 (fun z : SpaceTime => F l z.1 z.2) := by
  have hD := hasFDerivAt_jointWord_of_time_and_space F V hV ht hx l
  let Lₜ := smulRightL ℝ SpaceTime E (fst ℝ ℝ Space)
  let L (i : Fin 3) := smulRightL ℝ SpaceTime E ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (snd ℝ ℝ Space))
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun z => (hD z).differentiableAt,?_⟩
  rw [show fderiv ℝ (fun z : SpaceTime => F l z.1 z.2) = jointWordDerivative F V l from
    funext fun z => (hD z).fderiv]
  exact (Lₜ.continuous.comp (continuous_wordEvaluation V hV l)).add
    (continuous_finsetSum _ fun i _ => (L i).continuous.comp (continuous_wordEvaluation F hF (axis i::l)))

set_option maxHeartbeats 18000000 in
/-- Choose a jointly C² representative of the same closed Sobolev path.
The extended spatial words and time rates agree with the original L²
traces on every closed time slice. -/
theorem exists_joint_contDiffTwo_extension_with_spatialWords_of_sobolevTimePaths {T : ℝ} (hT : 0 < T)
    (U V W : List Space → Trace T (HilbertSpatialL2 E))
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (hV : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => V l t))
    (hW : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => W l t))
    (hUV : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (U l)) (V l t) (Icc 0 T) (t:ℝ))
    (hVW : ∀ (l : List Space) (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT.le (V l)) (W l t) (Icc 0 T) (t:ℝ)) :
    ∃ F G H : List Space → ℝ → Space →ᵇ E,
      (∀ l (t : Icc (0:ℝ) T), (U l t : Space → E) =ᵐ[volume] (F l t : Space → E) ∧
        (V l t : Space → E) =ᵐ[volume] (G l t : Space → E) ∧
        (W l t : Space → E) =ᵐ[volume] (H l t : Space → E)) ∧
      (∀ l t, HasDerivAt (F l) (G l t) t ∧ HasDerivAt (G l) (H l t) t) ∧
      (∀ l t, ContDiff ℝ ∞ (F l t : Space → E) ∧ ContDiff ℝ ∞ (G l t : Space → E)) ∧
      (∀ l, ContDiff ℝ 2 (fun z : SpaceTime => F l z.1 z.2)) ∧
      (∀ l t, (F l t : Space → E) = orderedDerivative l (F [] t : Space → E)) := by
  obtain ⟨B,hB,hBs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives U hU
  obtain ⟨C,hC,hCs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives V hV
  obtain ⟨D,hD,hDs⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives W hW
  let b (l : List Space) := traceExtension hT.le (B l)
  let c (l : List Space) := traceExtension hT.le (C l)
  let d (l : List Space) := traceExtension hT.le (D l)
  let F (l : List Space) := closedTimeValueExtension T (b l) (c l) (d l)
  let G (l : List Space) := closedTimeRateExtension T (c l) (d l)
  let H (l : List Space) := closedTimeAccelerationExtension T (d l)
  have hTime (l : List Space) := contDiffTwo_closedTimeValueExtension hT (b l) (c l) (d l)
    (fun t ht => by
      simpa only [b,c,traceExtension,projIcc_of_mem hT.le ht] using
        hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (U l) (V l) (B l) (C l)
          (hUV l) (hB l) (hC l) ⟨t,ht⟩)
    (fun t ht => by
      simpa only [c,d,traceExtension,projIcc_of_mem hT.le ht] using
        hasDerivWithinAt_boundedSpatialRepresentative_of_closedTrace hT (V l) (W l) (C l) (D l)
          (hVW l) (hC l) (hD l) ⟨t,ht⟩)
    ((D l).continuous.comp continuous_projIcc).continuousOn
  have hFt (l : List Space) (t : ℝ) : HasDerivAt (F l) (G l t) t := (hTime l).2.2.2.1 t
  have hGt (l : List Space) (t : ℝ) : HasDerivAt (G l) (H l t) t := (hTime l).2.2.2.2.1 t
  have hFc (l : List Space) : Continuous (F l) := continuous_iff_continuousAt.mpr fun t => (hFt l t).continuousAt
  have hGc (l : List Space) : Continuous (G l) := continuous_iff_continuousAt.mpr fun t => (hGt l t).continuousAt
  have hHc (l : List Space) : Continuous (H l) := (hTime l).2.2.2.2.2.1
  have spatialOnTrace (Z : List Space → Trace T (HilbertSpatialL2 E))
      (Zb : List Space → Trace T (Space →ᵇ E))
      (hZ : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t))
      (hZb : ∀ l t, (Z l t : Space → E) =ᵐ[volume] (Zb l t : Space → E))
      (l : List Space) (t : ℝ) (x : Space) :
      HasFDerivAt ((traceExtension hT.le (Zb l) t : Space →ᵇ E) : Space → E)
        (wordSpatialDerivative (fun w => traceExtension hT.le (Zb w)) l t x) x :=
    hasFDerivAt_finiteSobolev_boundedSpatialWord
      (fun w => Z w (projIcc 0 T hT.le t)) (hZ (l.length+3) (projIcc 0 T hT.le t))
      (fun w => Zb w (projIcc 0 T hT.le t)) (fun w _ => hZb w _) l le_rfl x
  have hb := spatialOnTrace U B hU hB
  have hc := spatialOnTrace V C hV hC
  have hd := spatialOnTrace W D hW hD
  have hForm (t : ℝ) : ∃ s k q : ℝ, ∀ l,
      F l t = b l s+k • c l s+q • d l s ∧ G l t = c l s+k • d l s := by
    by_cases ht : t < 0
    · refine ⟨0,t-0,(t-0)^2/2,fun l => ?_⟩
      exact ⟨closedTimeValueExtension_of_lt_zero T _ _ _ ht,
        closedTimeRateExtension_of_lt_zero T _ _ ht⟩
    · by_cases htT : T < t
      · refine ⟨T,t-T,(t-T)^2/2,fun l => ?_⟩
        exact ⟨closedTimeValueExtension_of_lt_end _ _ _ ht htT,
          closedTimeRateExtension_of_lt_end _ _ ht htT⟩
      · refine ⟨t,0,0,fun l => ?_⟩
        have hmem : t ∈ Icc 0 T := ⟨le_of_not_gt ht,le_of_not_gt htT⟩
        simp only [zero_smul,add_zero]
        exact ⟨(hTime l).1 hmem,(hTime l).2.1 hmem⟩
  have hSpatial (l : List Space) (t : ℝ) (x : Space) :
      HasFDerivAt (F l t : Space → E) (wordSpatialDerivative F l t x) x ∧
      HasFDerivAt (G l t : Space → E) (wordSpatialDerivative G l t x) x := by
    obtain ⟨s,k,q,hs⟩ := hForm t
    have hFderiv : wordSpatialDerivative F l t x =
        wordSpatialDerivative b l s x + k • wordSpatialDerivative c l s x +
          q • wordSpatialDerivative d l s x := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [wordSpatialDerivative,add_apply,smul_apply,sum_apply,smulRight_apply,
        Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hs (axis i::l)).1]
      simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,smul_add]
      rw [smul_comm (EuclideanSpace.proj i y) k,smul_comm (EuclideanSpace.proj i y) q]
    have hGderiv : wordSpatialDerivative G l t x =
        wordSpatialDerivative c l s x + k • wordSpatialDerivative d l s x := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [wordSpatialDerivative,add_apply,smul_apply,sum_apply,smulRight_apply,
        Finset.smul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hs (axis i::l)).2]
      simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,smul_add]
      rw [smul_comm (EuclideanSpace.proj i y) k]
    constructor
    · rw [(hs l).1,hFderiv]
      exact ((hb l s x).add ((hc l s x).const_smul k)).add ((hd l s x).const_smul q)
    · rw [(hs l).2,hGderiv]
      exact (hc l s x).add ((hd l s x).const_smul k)
  refine ⟨F,G,H,?_,fun l t => ⟨hFt l t,hGt l t⟩,?_,?_,?_⟩
  · intro l t
    have hF₀ : F l t = b l t := (hTime l).1 t.property
    have hG₀ : G l t = c l t := (hTime l).2.1 t.property
    have hH₀ : H l t = d l t := (hTime l).2.2.1 t.property
    rw [hF₀,hG₀,hH₀]
    simpa only [b,c,d,traceExtension,projIcc_of_mem hT.le t.property,Subtype.eta] using
      ⟨hB l t,hC l t,hD l t⟩
  · intro l t
    obtain ⟨s,k,q,hs⟩ := hForm t
    rw [(hs l).1,(hs l).2]
    let a := projIcc 0 T hT.le s
    exact ⟨((hBs l a).add (contDiff_const.smul (hCs l a))).add (contDiff_const.smul (hDs l a)),
      (hCs l a).add (contDiff_const.smul (hDs l a))⟩
  · intro l
    have hF₁ := contDiffOne_jointWord_of_time_and_space F G hFc hGc hFt (fun l t x => (hSpatial l t x).1)
    have hG₁ := contDiffOne_jointWord_of_time_and_space G H hGc hHc hGt (fun l t x => (hSpatial l t x).2)
    have hFder := hasFDerivAt_jointWord_of_time_and_space F G hGc hFt (fun l t x => (hSpatial l t x).1) l
    let Lₜ := smulRightL ℝ SpaceTime E (fst ℝ ℝ Space)
    let L (i : Fin 3) := smulRightL ℝ SpaceTime E ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (snd ℝ ℝ Space))
    rw [show (2:ℕ∞ω) = 1+1 from rfl,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (hFder z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (fun z : SpaceTime => F l z.1 z.2) = jointWordDerivative F G l from
      funext fun z => (hFder z).fderiv]
    exact (Lₜ.contDiff.comp (hG₁ l)).add (ContDiff.sum fun i _ => (L i).contDiff.comp (hF₁ (axis i::l)))

  · have hTraceWord (Z : List Space → Trace T (HilbertSpatialL2 E))
        (C : List Space → Trace T (Space →ᵇ E))
        (hZ : ∀ m t, HasSpatialWeakDerivativesTo m (fun l => Z l t))
        (hC : ∀ l t, (Z l t : Space → E) =ᵐ[volume] (C l t : Space → E))
        (hCs : ∀ l t, ContDiff ℝ ∞ (C l t : Space → E)) (l : List Space) (t : ℝ) :
        ((traceExtension hT.le (C l) t : Space →ᵇ E) : Space → E) =
          orderedDerivative l ((traceExtension hT.le (C []) t : Space →ᵇ E) : Space → E) := by
      let q := projIcc 0 T hT.le t
      let f : Space → E := C [] q
      have hF : ∀ l, ContDiff ℝ ∞ (orderedDerivative l f) := fun l =>
        contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l (hCs [] q).contDiffOn)
      have hRep (l : List Space) : (Z l q : Space → E) =ᵐ[volume] orderedDerivative l f := by
        induction l with
        | nil => exact hC [] q
        | cons e l ih =>
          exact (hZ (l.length+1) q l e (Nat.lt_succ_self l.length)).ae_eq_fderiv_of_contDiff (hF l) ih
      exact Measure.eq_of_ae_eq ((hC l q).symm.trans (hRep l)) (C l q).continuous (hF l).continuous
    intro l t
    obtain ⟨q,k,u,he⟩ := hForm t
    let L (a : ℝ) : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
    let B₀ : Space → E := b [] q
    let C₀ : Space → E := c [] q
    let D₀ : Space → E := d [] q
    have hb₀ : ContDiff ℝ ∞ B₀ := hBs [] (projIcc 0 T hT.le q)
    have hc₀ : ContDiff ℝ ∞ C₀ := hCs [] (projIcc 0 T hT.le q)
    have hd₀ : ContDiff ℝ ∞ D₀ := hDs [] (projIcc 0 T hT.le q)
    have hMain : (F [] t : Space → E) = fun x => (B₀ x+L k (C₀ x))+L u (D₀ x) := by
      rw [(he []).1]
      rfl
    have hb' : (b l q : Space → E) = orderedDerivative l B₀ := hTraceWord U B hU hB hBs l q
    have hc' : (c l q : Space → E) = orderedDerivative l C₀ := hTraceWord V C hV hC hCs l q
    have hd' : (d l q : Space → E) = orderedDerivative l D₀ := hTraceWord W D hW hD hDs l q
    funext x
    rw [hMain,(he l).1]
    change _ = orderedDerivative l (fun y => B₀ y+(L k ∘ C₀) y+(L u ∘ D₀) y) x
    rw [orderedDerivative_add isOpen_univ l (hb₀.add ((L k).contDiff.comp hc₀)).contDiffOn
      ((L u).contDiff.comp hd₀).contDiffOn (mem_univ x)]
    change _ = orderedDerivative l (fun y => B₀ y+(L k ∘ C₀) y) x+orderedDerivative l (L u ∘ D₀) x
    rw [orderedDerivative_add isOpen_univ l hb₀.contDiffOn ((L k).contDiff.comp hc₀).contDiffOn (mem_univ x)]
    change _ = orderedDerivative l B₀ x+orderedDerivative l (L k ∘ C₀) x+orderedDerivative l (L u ∘ D₀) x
    rw [orderedDerivative_map isOpen_univ l (L k) hc₀.contDiffOn (mem_univ x),
      orderedDerivative_map isOpen_univ l (L u) hd₀.contDiffOn (mem_univ x)]
    change (b l q : Space → E) x + k • (c l q : Space → E) x + u • (d l q : Space → E) x =
      orderedDerivative l B₀ x+k • orderedDerivative l C₀ x+u • orderedDerivative l D₀ x
    rw [hb',hc',hd']

end ChaplyginBlowup
