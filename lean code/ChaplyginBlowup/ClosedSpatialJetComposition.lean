import ChaplyginBlowup.PiolaKineticTimeBounds
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-! Spatial Faà di Bruno for fields with C¹ space-time spatial jets.
This uses the same ordered partition formula as the smooth particle
paths, applied on the actual time slices. -/

noncomputable section

open Set Filter ContinuousLinearMap Function
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 9000000 in
theorem contDiffOn_one_iteratedSpatialComposition
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set (ℝ × E)} {O : Set (ℝ × F)} (n : ℕ)
    {A : ℝ × F → G} {B : ℝ × E → F} (hB : ContDiffOn ℝ 1 B S)
    (hMap : MapsTo (fun z : ℝ × E => (z.1,B z)) S O)
    (hAx : ∀ z ∈ O, ContDiffAt ℝ ∞ (fun x => A (z.1,x)) z.2)
    (hBx : ∀ z ∈ S, ContDiffAt ℝ ∞ (fun x => B (z.1,x)) z.2)
    (hA : ∀ j ≤ n, ContDiffOn ℝ 1 (fun z : ℝ × F => iteratedFDeriv ℝ j (fun x => A (z.1,x)) z.2) O)
    (hJ : ∀ j ≤ n, ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => B (z.1,x)) z.2) S) :
    ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ n (fun x => A (z.1,B (z.1,x))) z.2) S := by
  let L (p : OrderedFinpartition n) := p.compAlongOrderedFinpartitionL ℝ E F G
  let P (p : OrderedFinpartition n) (z : ℝ × E) :=
    iteratedFDeriv ℝ p.length (fun x => A (z.1,x)) (B z)
  let Q (p : OrderedFinpartition n) (z : ℝ × E) (i : Fin p.length) :=
    iteratedFDeriv ℝ (p.partSize i) (fun x => B (z.1,x)) z.2
  have hP (p : OrderedFinpartition n) : ContDiffOn ℝ 1 (P p) S :=
    (hA p.length p.length_le).comp (contDiffOn_fst.prodMk hB) hMap
  have hQ (p : OrderedFinpartition n) : ContDiffOn ℝ 1 (Q p) S :=
    contDiffOn_pi.mpr fun i => hJ (p.partSize i) (p.partSize_le i)
  have hTerm (p : OrderedFinpartition n) :
      ContDiffOn ℝ 1 (fun z : ℝ × E => L p (P p z) (Q p z)) S :=
    ((L p).analyticOnNhd_uncurry_of_multilinear (s := univ)).contDiff.comp_contDiffOn ((hP p).prodMk (hQ p))
  apply (ContDiffOn.sum (fun p _ => hTerm p)).congr
  intro z hz
  have hm : (n:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have ha : ContDiffAt ℝ n (fun x : F => A (z.1,x)) (B z) := (hAx _ (hMap hz)).of_le hm
  have hb : ContDiffAt ℝ n (fun x : E => B (z.1,x)) z.2 := (hBx z hz).of_le hm
  exact iteratedFDeriv_comp (f := fun x : E => B (z.1,x))
    (g := fun x : F => A (z.1,x)) (x := z.2) ha hb le_rfl

theorem velocityJacobian_spatialJet_contDiffOn_one {S : Set SpaceTime}
    {X : SpaceTime → Space}
    (hX : ∀ n, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => X (z.1,x)) z.2) S)
    (n : ℕ) :
    ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => velocityJacobian X (z.1,x)) z.2) S := by
  let C := continuousMultilinearCurryRightEquiv' ℝ n Space Space
  apply (C.toContinuousLinearEquiv.contDiff.comp_contDiffOn (hX (n+1))).congr
  intro z _
  change iteratedFDeriv ℝ n (fderiv ℝ (fun x => X (z.1,x))) z.2 =
    C (iteratedFDeriv ℝ (n+1) (fun x => X (z.1,x)) z.2)
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, C.apply_symm_apply]


theorem contDiffOn_one_of_spatialJet_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set (ℝ × E)} {f : ℝ × E → F}
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ 0 (fun x => f (z.1,x)) z.2) S) :
    ContDiffOn ℝ 1 f S := by
  let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
  apply (L.contDiff.comp_contDiffOn hf).congr
  intro z _
  change f z = L (iteratedFDeriv ℝ 0 (fun x => f (z.1,x)) z.2)
  rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
  exact (L.apply_symm_apply (f z)).symm

theorem contDiffOn_one_iteratedSpatialPair
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set (ℝ × E)} {f : ℝ × E → F} {g : ℝ × E → G} (j : ℕ)
    (hfs : ∀ z ∈ S, ContDiffAt ℝ ∞ (fun x => f (z.1,x)) z.2)
    (hgs : ∀ z ∈ S, ContDiffAt ℝ ∞ (fun x => g (z.1,x)) z.2)
    (hf : ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => f (z.1,x)) z.2) S)
    (hg : ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => g (z.1,x)) z.2) S) :
    ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => (f (z.1,x),g (z.1,x))) z.2) S := by
  let P := (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin j => E) F G).toContinuousLinearEquiv
  apply (P.contDiff.comp_contDiffOn (hf.prodMk hg)).congr
  intro z hz
  exact iteratedFDeriv_prodMk (hfs z hz) (hgs z hz)
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)

theorem contDiffOn_one_iteratedSpatialMap
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {S : Set (ℝ × E)} {f : ℝ × E → F} {L : F → G}
    (j : ℕ)
    (hfs : ∀ z ∈ S, ContDiffAt ℝ ∞ (fun x => f (z.1,x)) z.2)
    (hL : ∀ z ∈ S, ContDiffAt ℝ ∞ L (f z))
    (hf : ∀ k, ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ k (fun x => f (z.1,x)) z.2) S) :
    ContDiffOn ℝ 1 (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => L (f (z.1,x))) z.2) S := by
  let O : Set (ℝ × F) := {y | ContDiffAt ℝ ∞ L y.2}
  let A (z : ℝ × F) := L z.2
  have hA (k : ℕ) : ContDiffOn ℝ 1 (fun z : ℝ × F =>
      iteratedFDeriv ℝ k (fun x => A (z.1,x)) z.2) O := by
    intro z hz
    have hk : (1:ℕ∞ω)+(k:ℕ∞ω) ≤ ∞ := by
      simpa only [Nat.cast_succ,add_comm] using
        (ENat.natCast_le_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl (k+1))
    have hd := (show ContDiffAt ℝ ∞ L z.2 from hz).iteratedFDeriv_right (m := 1) (i := k) hk
    exact (hd.comp z contDiff_snd.contDiffAt).contDiffWithinAt
  exact contDiffOn_one_iteratedSpatialComposition (O := O) (A := A) (B := f) j
    (contDiffOn_one_of_spatialJet_zero (hf 0)) (fun z hz => hL z hz)
    (fun z hz => hz) hfs (fun k _ => hA k) (fun k _ => hf k)

end ChaplyginBlowup.Acoustic
