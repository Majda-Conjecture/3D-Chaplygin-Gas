import ChaplyginBlowup.SeedBilinearHigherTimeGrades
import ChaplyginBlowup.WeightedSlabJetNorm
import ChaplyginBlowup.SeedGevreySpatialLinear

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Subtract two differentiated terms of the same closed-slab forcing. -/
theorem closedWord_sub_spatial_grade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A B R : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) (l : List SpaceTime) (f g : SpaceTime → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ f S → ContDiffOn ℝ ∞ g S →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l f (t,x)) A R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l g (t,x)) B R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S l (fun z => f z-g z) (t,x)) (A+B) R := by
  intro S hf hg gf gg
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have jet {w : SpaceTime → E} (hw : ContDiffOn ℝ ∞ w S) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs hw l).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun (x : Space) _ => ⟨t.property,mem_univ x⟩))
  let L := -ContinuousLinearMap.id ℝ E
  have form (x : Space) : orderedDerivativeWithin S l (fun z => f z-g z) (t,x) =
      orderedDerivativeWithin S l f (t,x)+(-orderedDerivativeWithin S l g (t,x)) := by
    have hz : (t.val,x) ∈ S := ⟨t.property,mem_univ x⟩
    have eq : (fun z => f z-g z) = f+(L ∘ g) := by funext z; exact sub_eq_add_neg _ _
    rw [eq,orderedDerivativeWithin_add_eq hs hf (L.contDiff.comp_contDiffOn hg) l hz,Pi.add_apply,
      orderedDerivativeWithin_map hs hg L l hz]
    rfl
  simp_rw [form]
  exact gf.add (jet hf) (jet hg).neg (gg.neg (jet hg))

end ChaplyginBlowup.Seed
