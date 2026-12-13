import ChaplyginBlowup.SeedClosedTimeDifferenceGrade

noncomputable section
open Set Finset
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem closedWord_sum_spatial_grade {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T R : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) (l : List SpaceTime)
    (s : Finset ι) (f : ι → SpaceTime → E) (A : ι → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    (∀ i ∈ s, ContDiffOn ℝ ∞ (f i) S) →
    (∀ i ∈ s, SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (f i) (t,x)) (A i) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => ∑ i ∈ s, f i z) (t,x))
      (∑ i ∈ s, A i) R := by
  intro S sm g
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sumjets (j : List SpaceTime) : EqOn (orderedDerivativeWithin S j (fun z => ∑ i ∈ s, f i z))
      (fun z => ∑ i ∈ s, orderedDerivativeWithin S j (f i) z) S := by
    induction j with
    | nil => exact fun _ _ => rfl
    | cons e j ih =>
      intro z hz
      have hd (i) (hi : i ∈ s) := (orderedDerivativeWithin_contDiffOn hs (sm i hi) j).differentiableOn (by simp) z hz
      change fderivWithin ℝ (orderedDerivativeWithin S j (fun z => ∑ i ∈ s, f i z)) S z e = _
      rw [fderivWithin_congr' ih hz,fderivWithin_fun_sum (hs z hz) hd,_root_.sum_apply]
      rfl
  have form (x : Space) := sumjets l (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  change ∀ x : Space, orderedDerivativeWithin S l (fun z => ∑ i ∈ s, f i z) (t,x) =
    ∑ i ∈ s, orderedDerivativeWithin S l (f i) (t,x) at form
  simp_rw [form]
  exact SpatialGevreyL2.finset_sum s (fun i hi => contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs (sm i hi) l).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun (x : Space) _ => ⟨t.property,mem_univ x⟩))) g

theorem closedWord_add_spatial_grade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T R A B : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) (l : List SpaceTime) (f g : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l f (t,x)) A R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l g (t,x)) B R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => f z+g z) (t,x)) (A+B) R := by
  intro S hf hg gf gg
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sm {w : SpaceTime → E} (hw : ContDiffOn ℝ ∞ w S) : ContDiff ℝ ∞ (fun x : Space => orderedDerivativeWithin S l w (t,x)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs hw l).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have eq (x : Space) : orderedDerivativeWithin S l (fun z => f z+g z) (t,x) =
      orderedDerivativeWithin S l f (t,x)+orderedDerivativeWithin S l g (t,x) :=
    orderedDerivativeWithin_add_eq hs hf hg l (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  simp_rw [eq]
  exact gf.add (sm hf) (sm hg) gg

end ChaplyginBlowup.Seed
