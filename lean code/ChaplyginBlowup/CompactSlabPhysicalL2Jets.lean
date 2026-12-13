import ChaplyginBlowup.SpatialWeakCommutator
import ChaplyginBlowup.ClosedSlabBoundedTraceCalculus
import ChaplyginBlowup.CompactSlabBoundedTraces
import ChaplyginBlowup.CompactSpatialIndicatorL2
import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.SmoothSpatialL2Jets

/-! A jointly smooth field with a common compact spatial support has
all the genuine L² time traces, including the closed faces. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff BoundedContinuousFunction Topology

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 22000000 in
theorem exists_compactSlab_physicalL2Jets {T : ℝ} (hT : 0 < T) {K : Set Space}
    (hK : IsCompact K) {F : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let D (i : ℕ) := orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) F
    ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) →
    ∃ U : ℕ → List Space → Trace T (HilbertSpatialL2 E),
      (∀ i l (t : I), (U i l t : Space → E) =ᵐ[volume] orderedDerivative l (fun x => D i (t,x))) ∧
      (∀ i m (t : I), HasSpatialWeakDerivativesTo m (fun l => U i l t)) ∧
      ∀ i l (t : I), HasDerivWithinAt (traceExtension hT.le (U i l)) (U (i+1) l t) I t := by
  intro I S D hF hOff
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have hDc (i : ℕ) : ContDiffOn ℝ ∞ (D i) S := orderedDerivativeWithin_contDiffOn hS hF _
  have hDOff (i : ℕ) (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : D i (t,x) = 0 := by
    induction i generalizing t x with
    | zero => exact hOff t ht x hx
    | succ i ih =>
      have hn : ∀ᶠ z : SpaceTime in 𝓝[S] (t,x), z.2 ∉ K := by
        have hk : (Kᶜ : Set Space) ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
        exact ((continuous_snd.tendsto (t,x)).eventually (p := fun y => y ∉ K) hk).filter_mono nhdsWithin_le_nhds
      have he : D i =ᶠ[𝓝[S] (t,x)] (0 : SpaceTime → E) := by
        filter_upwards [self_mem_nhdsWithin,hn] with z hz hzk
        exact ih z.1 hz.1 z.2 hzk
      change orderedDerivativeWithin S (List.replicate (i+1) ((1,0):SpaceTime)) F (t,x) = 0
      rw [List.replicate_succ]
      change fderivWithin ℝ (D i) S (t,x) (1,0) = 0
      have hz : fderivWithin ℝ (D i) S (t,x) = 0 :=
        (he.fderivWithin_eq (show D i (t,x) = (0 : SpaceTime → E) (t,x) from ih t ht x hx)).trans
          (by simp only [fderivWithin_zero,Pi.zero_apply])
      rw [hz,zero_apply]
  let Q (i : ℕ) (l : List Space) := orderedDerivativeWithin S (l.map fun x => ((0:ℝ),x)) (D i)
  have hQc (i : ℕ) (l : List Space) : ContDiffOn ℝ ∞ (Q i l) S :=
    orderedDerivativeWithin_contDiffOn hS (hDc i) _
  have hQread (i : ℕ) (l : List Space) (t : I) (x : Space) :
      Q i l (t,x) = orderedDerivative l (fun y => D i (t,y)) x :=
    orderedDerivativeWithin_spaceSlice hI (hDc i) t.property l x
  have hQOff (i : ℕ) (l : List Space) (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) :
      Q i l (t,x) = 0 := by
    rw [hQread i l ⟨t,ht⟩,orderedDerivative_congr hK.isClosed.isOpen_compl l
      (fun y hy => hDOff i t ht y hy) hx]
    cases l with
    | nil => rfl
    | cons e l => rw [orderedDerivative_const_nonempty (0:E) _ (by simp)]; rfl
  choose B hB using fun i l => exists_compactSlab_boundedTrace hK (hQc i l).continuousOn (hQOff i l)
  let A : (Space →ᵇ E) →L[ℝ] HilbertSpatialL2 E := compactIndicatorSpatialL2 hK
  let U (i : ℕ) (l : List Space) : Trace T (HilbertSpatialL2 E) :=
    ⟨A ∘ B i l,A.continuous.comp (B i l).continuous⟩
  have hU (i : ℕ) (l : List Space) (t : I) :
      (U i l t : Space → E) =ᵐ[volume] orderedDerivative l (fun x => D i (t,x)) := by
    have hRep := compactIndicatorSpatialL2_ae hK (B i l t)
      (fun x hx => (hB i l t x).trans (hQOff i l t t.property x hx))
    exact hRep.trans (Eventually.of_forall fun x => (hB i l t x).trans (hQread i l t x))
  refine ⟨U,hU,?_,?_⟩
  · intro i m t
    have hDi : ContDiff ℝ ∞ (fun x => D i (t,x)) := contDiffOn_univ.mp
      ((hDc i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
    obtain ⟨J,hJ,hWeak⟩ := exists_smoothSpatialL2Jets hDi m
      (fun l _ => (Lp.memLp (U i (l.map axis) t)).ae_eq (hU i _ t))
    intro l e hl
    have hL : U i l t = J l := Lp.ext ((hU i l t).trans (hJ l hl.le).symm)
    have hE : U i (e::l) t = J (e::l) := Lp.ext
      ((hU i (e::l) t).trans (hJ (e::l) (show (e::l).length ≤ m from hl)).symm)
    change IsSpatialWeakDerivative e (U i l t) (U i (e::l) t)
    rw [hL,hE]
    exact hWeak l hl e
  · intro i l t
    have hQt (z : SpaceTime) (hz : z ∈ S) :
        fderivWithin ℝ (Q i l) S z (1,0) = Q (i+1) l z :=
      by
        have he := (orderedDerivativeWithin_slab_directional hT (l.map fun x => ((0:ℝ),x))
          ((1,0):SpaceTime) (hDc i) hz).symm
        have hStep : D (i+1) = fun z => fderivWithin ℝ (D i) S z (1,0) := by
          change orderedDerivativeWithin S (List.replicate (i+1) ((1,0):SpaceTime)) F = _
          rw [List.replicate_succ]
          rfl
        show fderivWithin ℝ (Q i l) S z (1,0) =
          orderedDerivativeWithin S (l.map fun x => ((0:ℝ),x)) (D (i+1)) z
        rw [hStep]
        exact he
    have hBd (s : I) (x : Space) :
        HasDerivWithinAt (fun r => traceExtension hT.le (B i l) r x) (B (i+1) l s x) I s := by
      have hz : ((s:ℝ),x) ∈ S := ⟨s.property,mem_univ x⟩
      have hDq := ((hQc i l).differentiableOn (by simp) ((s:ℝ),x) hz).hasFDerivWithinAt
      have hMap : MapsTo (fun r : ℝ => (r,x)) I S := fun r hr => ⟨hr,mem_univ x⟩
      have h := hDq.comp_hasDerivWithinAt (s:ℝ) ((hasDerivWithinAt_id (s:ℝ) I).prodMk (hasDerivWithinAt_const (s:ℝ) I x))
        hMap
      change HasDerivWithinAt (fun r => Q i l (r,x))
        (fderivWithin ℝ (Q i l) S (s,x) (1,0)) I s at h
      rw [hQt _ hz,← hB (i+1) l s x] at h
      refine h.congr (fun r hr => ?_) ?_
      · rw [traceExtension,projIcc_of_mem hT.le hr]
        exact hB i l ⟨r,hr⟩ x
      · rw [traceExtension,projIcc_of_mem hT.le s.property]
        exact hB i l s x
    exact A.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ)
      (hasDerivWithinAt_boundedTrace_of_evaluations hT.le hBd t)

end ChaplyginBlowup.Seed
