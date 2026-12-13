import ChaplyginBlowup.OrderedCoefficientInverse
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.MomentumTime

/-! Joint regularity of all spatial derivatives after composing with
a particle map. Each differentiation uses Cartesian chain and
product rules at the same time. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slabSpatialJet (l : List Space) (f : SpaceTime → E) (z : SpaceTime) : E :=
  orderedDerivative l (fun x => f (z.1,x)) z.2

private theorem contDiffOn_slabSpatialJet_smul
    {I : Set ℝ} {n : ℕ∞ω} {f : SpaceTime → ℝ} {g : SpaceTime → E}
    (hf : ∀ t ∈ I, ContDiff ℝ ∞ (fun x => f (t,x)))
    (hg : ∀ t ∈ I, ContDiff ℝ ∞ (fun x => g (t,x)))
    (l : List Space)
    (hF : ∀ p ∈ derivativePartitions l, ContDiffOn ℝ n (slabSpatialJet p.1 f) (I ×ˢ univ))
    (hG : ∀ p ∈ derivativePartitions l, ContDiffOn ℝ n (slabSpatialJet p.2 g) (I ×ˢ univ)) :
    ContDiffOn ℝ n (slabSpatialJet l (fun z => f z • g z)) (I ×ˢ univ) := by
  let P (p : List Space × List Space) (z : SpaceTime) :=
    slabSpatialJet p.1 f z • slabSpatialJet p.2 g z
  have hsum (L : List (List Space × List Space)) (hL : ∀ p ∈ L, p ∈ derivativePartitions l) :
      ContDiffOn ℝ n (fun z => (L.map fun p => P p z).sum) (I ×ˢ univ) := by
    induction L with
    | nil => exact contDiffOn_const
    | cons p L ih =>
      have hp := hL p List.mem_cons_self
      exact ((hF p hp).smul (hG p hp)).add (ih (fun q hq => hL q (List.mem_cons_of_mem p hq)))
  apply (hsum (derivativePartitions l) (fun _ hp => hp)).congr
  intro z hz
  exact orderedDerivative_smul_eq_partitionSum l (hf z.1 hz.1) (hg z.1 hz.1) z.2

set_option maxHeartbeats 11000000 in
theorem contDiffOn_slabSpatialJet_particleComp {I : Set ℝ} {n : ℕ∞ω}
    {X : SpaceTime → Space}
    (hXs : ∀ t ∈ I, ContDiff ℝ ∞ (fun x => X (t,x)))
    (hX : ∀ l, ContDiffOn ℝ n (slabSpatialJet l X) (I ×ˢ univ)) :
    ∀ l (v : SpaceTime → E),
      (∀ t ∈ I, ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ q, ContDiffOn ℝ n (slabSpatialJet q v) (I ×ˢ univ)) →
      ContDiffOn ℝ n (slabSpatialJet l (fun z => v (z.1,X z))) (I ×ˢ univ) := by
  suffices h : ∀ b : ℕ, ∀ l : List Space, l.length ≤ b → ∀ v : SpaceTime → E,
      (∀ t ∈ I, ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ q, ContDiffOn ℝ n (slabSpatialJet q v) (I ×ˢ univ)) →
      ContDiffOn ℝ n (slabSpatialJet l (fun z => v (z.1,X z))) (I ×ˢ univ) from
    fun l => h l.length l le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ v _ hV
      exact (hV []).comp (contDiffOn_fst.prodMk (hX [])) (fun z hz => ⟨hz.1,mem_univ _⟩)
    | append_singleton l d _ =>
      intro hl v hv hV
      have hlt : l.length < b := by simpa only [List.length_append,List.length_singleton,Nat.succ_le_iff] using hl
      let W (i : Fin 3) (z : SpaceTime) := slabSpatialJet [axis i] v z
      let p (i : Fin 3) (z : SpaceTime) := (slabSpatialJet [d] X z) i
      let u (i : Fin 3) (z : SpaceTime) := W i (z.1,X z)
      have hExp (t : ℝ) (ht : t ∈ I) :
          directional d (fun x => v (t,X (t,x))) =
            fun x => ∑ i, p i (t,x) • u i (t,x) := by
        funext x
        let Y (y : Space) := X (t,y)
        let C (y : Space) := v (t,y)
        let h := fderiv ℝ Y x d
        have hY : HasFDerivAt Y (fderiv ℝ Y x) x := ((hXs t ht).differentiable (by simp) x).hasFDerivAt
        have hC : HasFDerivAt C (fderiv ℝ C (Y x)) (Y x) :=
          ((hv t ht).differentiable (by simp) (Y x)).hasFDerivAt
        change fderiv ℝ (C ∘ Y) x d = _
        rw [(hC.comp x hY).fderiv,comp_apply]
        change fderiv ℝ C (Y x) h = ∑ i : Fin 3, h i • fderiv ℝ C (Y x) (axis i)
        have hh : ∑ i : Fin 3, h i • axis i = h := by
          simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr h
        conv_lhs => rw [← hh,map_sum]
        exact sum_congr rfl (fun i _ => (fderiv ℝ C (Y x)).map_smul _ _)
      have hWp (i : Fin 3) (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ (fun x => W i (t,x)) :=
        contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ (hv t ht).contDiffOn)
      have hWs (i : Fin 3) (q : List Space) :
          ContDiffOn ℝ n (slabSpatialJet q (W i)) (I ×ˢ univ) := by
        have he : slabSpatialJet q (W i) = slabSpatialJet (q++[axis i]) v := by
          funext z
          exact congrFun (orderedDerivative_append_eq q [axis i] (fun x => v (z.1,x))).symm z.2
        rw [he]
        exact hV _
      have hps (i : Fin 3) (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ (fun x => p i (t,x)) :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
          (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ (hXs t ht).contDiffOn))
      have hpc (i : Fin 3) (q : List Space) : ContDiffOn ℝ n (slabSpatialJet q (p i)) (I ×ˢ univ) := by
        apply (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffOn).comp (hX (q++[d]))
          (fun z _ => mem_univ _)).congr
        intro z hz
        have hS : ContDiff ℝ ∞ (fun x => slabSpatialJet [d] X (z.1,x)) :=
          contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ (hXs z.1 hz.1).contDiffOn)
        change orderedDerivative q ((EuclideanSpace.proj i : Space →L[ℝ] ℝ) ∘
          (fun x => slabSpatialJet [d] X (z.1,x))) z.2 = _
        rw [orderedDerivative_map isOpen_univ _ _ hS.contDiffOn (mem_univ _)]
        change _ = (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (orderedDerivative (q++[d]) (fun x => X (z.1,x)) z.2)
        rw [orderedDerivative_append_eq]
        rfl
      have hus (i : Fin 3) (t : ℝ) (ht : t ∈ I) : ContDiff ℝ ∞ (fun x => u i (t,x)) :=
        (hWp i t ht).comp (hXs t ht)
      have hProd (i : Fin 3) : ContDiffOn ℝ n
          (slabSpatialJet l (fun z => p i z • u i z)) (I ×ˢ univ) := by
        refine contDiffOn_slabSpatialJet_smul (hps i) (hus i) l (fun q _ => hpc i q.1) ?_
        intro q hq
        have hLen := derivativePartitions_length hq
        exact ih l.length hlt q.2 (by omega) (W i) (hWp i) (hWs i)
      apply (ContDiffOn.sum (fun i (_ : i ∈ (univ : Finset (Fin 3))) => hProd i)).congr
      intro z hz
      unfold slabSpatialJet
      rw [orderedDerivative_append_eq]
      change orderedDerivative l (directional d (fun x => v (z.1,X (z.1,x)))) z.2 = _
      rw [hExp z.1 hz.1]
      exact orderedDerivative_finset_sum isOpen_univ l (univ : Finset (Fin 3))
        (fun i x => p i (z.1,x) • u i (z.1,x))
        (fun i _ => ((hps i z.1 hz.1).smul (hus i z.1 hz.1)).contDiffOn) (mem_univ _)

end ChaplyginBlowup
