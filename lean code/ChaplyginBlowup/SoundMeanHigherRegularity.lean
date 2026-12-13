import ChaplyginBlowup.SoundJointDerivative
import ChaplyginBlowup.SoundPhysicalSpatialJets
import ChaplyginBlowup.CylindricalJets
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.TimeSobolevTrace

/-! The spatially differentiated mean equation is the time equation for
each of the same physical spatial jets. It bootstraps the joint
regularity to every time order, including the one-sided endpoints. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)
local notation "Op" => (AcousticFibre →L[ℝ] AcousticFibre)

private theorem trace_orderedJet_append {T : ℝ} (U : Word → Trace T Cᵇ)
    (hX : ∀ l t x, HasFDerivAt (U l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => U (i::l) t x)) x)
    (t : Icc (0:ℝ) T) (l q : Word) :
    orderedDerivative (l.map axis) (U q t : Space → AcousticFibre) = U (l++q) t :=
  (soundSpatialJets_eq_orderedDerivative
    (fun j x => U (j++q) t x) (fun j x => hX (j++q) t x) l).symm

set_option maxHeartbeats 17000000 in
theorem soundMean_trace_smoothOn_of_equation {T : ℝ} (hT : 0 < T) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∀ (U D : Word → Trace T Cᵇ)
      (A : Fin 3 → SpaceTime → Op) (B : SpaceTime → Op) (F : SpaceTime → AcousticFibre),
      (∀ i, ContDiffOn ℝ ∞ (A i) S) → ContDiffOn ℝ ∞ B S → ContDiffOn ℝ ∞ F S →
      (∀ l t x, HasFDerivAt (U l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => U (i::l) t x)) x) →
      (∀ l t x, HasFDerivAt (D l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => D (i::l) t x)) x) →
      (∀ l (t : I), HasDerivWithinAt (traceExtension hT.le (U l)) (D l t) I t) →
      (∀ (t : I) x, D [] t x = (∑ i, A i (t,x) (U [i] t x))+B (t,x) (U [] t x)+F (t,x)) →
      ∀ l, ContDiffOn ℝ ∞ (fun z : SpaceTime => traceExtension hT.le (U l) z.1 z.2) S := by
  intro I S U D A B F hA hB hF hU hD hUt hEq
  let P (l : Word) (z : SpaceTime) := traceExtension hT.le (U l) z.1 z.2
  let Q (l : Word) (z : SpaceTime) := traceExtension hT.le (D l) z.1 z.2
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (hf : ContDiffOn ℝ ∞ f S) (t : I) : ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  let J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (l : Word) (f : SpaceTime → E) (z : SpaceTime) :=
    orderedDerivativeWithin S (l.map (fun i => ((0:ℝ),axis i))) f z
  have hJ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (hf : ContDiffOn ℝ ∞ f S) (l : Word) : ContDiffOn ℝ ∞ (J l f) S :=
    orderedDerivativeWithin_contDiffOn ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hf _
  have hJval {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (hf : ContDiffOn ℝ ∞ f S) (l : Word) (t : I) (x : Space) :
      J l f (t,x) = orderedDerivative (l.map axis) (fun y => f (t,y)) x := by
    simpa only [J,List.map_map,Function.comp_def] using
      orderedDerivativeWithin_spaceSlice (uniqueDiffOn_Icc hT) hf t.property (l.map axis) x
  let G (C : SpaceTime → Op) (q l : Word) (z : SpaceTime) :=
    ((derivativePartitions l).map fun p => J p.1 C z (P (p.2++q) z)).sum
  have hRead (C : SpaceTime → Op) (hC : ContDiffOn ℝ ∞ C S)
      (q l : Word) (t : I) (x : Space) :
      orderedDerivative (l.map axis) (fun y => C (t,y) (U q t y)) x = G C q l (t,x) := by
    have hUp := soundSpatialJets_contDiff _ (fun l y => hU l t y) q
    have he := orderedDerivative_clm_apply isOpen_univ (l.map axis) (hSlice hC t).contDiffOn
      hUp.contDiffOn (mem_univ x)
    rw [he,derivativePartitions_map]
    dsimp only []
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    change orderedDerivative (p.1.map axis) (fun y => C (t,y)) x
        (orderedDerivative (p.2.map axis) (U q t : Space → AcousticFibre) x) =
      J p.1 C (t,x) (P (p.2++q) (t,x))
    rw [← hJval hC,trace_orderedJet_append U hU]
    simp only [P,traceExtension,projIcc_of_mem hT.le t.property,Subtype.coe_eta]
  have hFormula (l : Word) : EqOn (Q l)
      (fun z => (∑ i, G (A i) [i] l z)+G B [] l z+J l F z) S := by
    rintro ⟨t,x⟩ hz
    let s : I := ⟨t,hz.1⟩
    have hs : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le hz.1
    have hSum (i : Fin 3) : ContDiff ℝ ∞ (fun y => A i (t,y) (U [i] s y)) :=
      (hSlice (hA i) s).clm_apply (soundSpatialJets_contDiff _ (fun j y => hU j s y) [i])
    have hLo : ContDiff ℝ ∞ (fun y => B (t,y) (U [] s y)) :=
      (hSlice hB s).clm_apply (soundSpatialJets_contDiff _ (fun j y => hU j s y) [])
    have hS₀ : ContDiff ℝ ∞ (fun y => ∑ i, A i (t,y) (U [i] s y)) :=
      ContDiff.sum (fun i _ => hSum i)
    have hExact : (D [] s : Space → AcousticFibre) =
        fun y => (∑ i, A i (t,y) (U [i] s y))+B (t,y) (U [] s y)+F (t,y) :=
      funext (hEq s)
    change D l (projIcc 0 T hT.le t) x = _
    have hDread : orderedDerivative (l.map axis) (D [] s : Space → AcousticFibre) x = D l s x := by
      simpa only [List.append_nil] using congrFun (trace_orderedJet_append D hD s l []) x
    rw [hs,← hDread,hExact]
    let a (y : Space) := ∑ i, A i (t,y) (U [i] s y)
    let b (y : Space) := B (t,y) (U [] s y)
    let g (y : Space) := F (t,y)
    let j := l.map axis
    have h₁ : orderedDerivative j (fun y => a y+b y+g y) x =
        orderedDerivative j (fun y => a y+b y) x+orderedDerivative j g x :=
      orderedDerivative_add isOpen_univ j (hS₀.add hLo).contDiffOn (hSlice hF s).contDiffOn (mem_univ x)
    have h₂ : orderedDerivative j (fun y => a y+b y) x =
        orderedDerivative j a x+orderedDerivative j b x :=
      orderedDerivative_add isOpen_univ j hS₀.contDiffOn hLo.contDiffOn (mem_univ x)
    have h₃ : orderedDerivative j a x = ∑ i, G (A i) [i] l (t,x) := by
      have he := orderedDerivative_finset_sum isOpen_univ j (univ : Finset (Fin 3))
        (fun i y => A i (t,y) (U [i] s y)) (fun i _ => (hSum i).contDiffOn) (mem_univ x)
      exact he.trans (sum_congr rfl (fun i _ => hRead (A i) (hA i) [i] l s x))
    change orderedDerivative j (fun y => a y+b y+g y) x =
      (∑ i, G (A i) [i] l (t,x))+G B [] l (t,x)+J l F (t,x)
    rw [h₁,h₂,h₃]
    exact congrArg₂ (·+·) (congrArg (fun q => (∑ i, G (A i) [i] l (t,x))+q)
      (hRead B hB [] l s x)) (hJval hF l s x).symm
  let R (l : Word) (z : SpaceTime) :=
    (fst ℝ ℝ Space).smulRight (Q l z)+
      (soundSpatialDifferential (fun i => P (i::l) z)).comp (snd ℝ ℝ Space)
  have hDerivative (l : Word) (z : SpaceTime) (hz : z ∈ S) :
      HasFDerivWithinAt (P l) (R l z) S z := by
    let s : I := ⟨z.1,hz.1⟩
    have hs : projIcc 0 T hT.le z.1 = s := projIcc_of_mem hT.le hz.1
    have hx : HasFDerivAt ((traceExtension hT.le (U l) z.1 : Cᵇ) : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => P (i::l) z)) z.2 := by
      simpa only [P,traceExtension,hs] using hU l s z.2
    have h := hasFDerivWithinAt_eval_time_space (hUt l s) hx
    exact h.congr_fderiv (by simp only [R,Q,traceExtension,hs])
  have hInd (n : ℕ) : ∀ l, ContDiffOn ℝ n (P l) S := by
    induction n with
    | zero =>
      intro l
      apply contDiffOn_zero.mpr
      exact ((((U l).continuous.comp continuous_projIcc).comp continuous_fst).eval continuous_snd).continuousOn
    | succ n ih =>
      intro l
      have hlim : (n : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
      have hG (C : SpaceTime → Op) (hC : ContDiffOn ℝ ∞ C S) (q : Word) : ContDiffOn ℝ n (G C q l) S := by
        have hList (L : List (Word × Word)) : ContDiffOn ℝ n
            (fun z => (L.map fun p => J p.1 C z (P (p.2++q) z)).sum) S := by
          induction L with
          | nil => exact contDiffOn_const
          | cons p L ihL =>
            exact (((hJ hC p.1).of_le hlim).clm_apply (ih (p.2++q))).add ihL
        exact hList _
      have hQ : ContDiffOn ℝ n (Q l) S := by
        refine (((ContDiffOn.sum (fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
          hG (A i) (hA i) [i])).add (hG B hB [])).add ((hJ hF l).of_le hlim)).congr ?_
        intro z hz
        exact hFormula l hz
      have hX : ContDiffOn ℝ n (fun z => soundSpatialDifferential (fun i => P (i::l) z)) S := by
        unfold soundSpatialDifferential
        exact ContDiffOn.sum fun i _ =>
          (smulRightL ℝ Space AcousticFibre (EuclideanSpace.proj i)).contDiff.comp_contDiffOn (ih (i::l))
      have hR : ContDiffOn ℝ n (R l) S :=
        ((smulRightL ℝ SpaceTime AcousticFibre (fst ℝ ℝ Space)).contDiff.comp_contDiffOn hQ).add
          (hX.clm_comp contDiffOn_const)
      rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)]
      refine ⟨?_,R l,hR,hDerivative l⟩
      intro he
      exact ((show ((n : ℕ∞ω) ≠ ω) from WithTop.coe_ne_top) he).elim
  exact fun l => contDiffOn_infty.mpr (fun n => hInd n l)

end ChaplyginBlowup.Acoustic
