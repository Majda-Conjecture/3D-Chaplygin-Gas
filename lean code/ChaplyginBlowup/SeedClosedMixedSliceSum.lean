import ChaplyginBlowup.SeedClosedTimeFiniteSum
import ChaplyginBlowup.SeedClosedTimeDifferenceGrade
import ChaplyginBlowup.SeedPreparedTransverseProjectionMixed

/-! The slow material term and the two physical divergences in the
scalar remainder are added after taking angle and time derivatives. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem closed_profile_mixed_add_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T A B R : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) (d : List SpaceTime)
    (α : List (SpaceTime × ℝ)) (θ : ℝ) (f g : SpaceTime × ℝ → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let slice (h : SpaceTime × ℝ → E) (z : SpaceTime) := orderedDerivativeWithin Ω α h (z,θ)
    let read (h : SpaceTime × ℝ → E) (x : Space) := orderedDerivativeWithin S d (slice h) (t,x)
    ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
    SpatialGevreyL2 (read f) A R → SpatialGevreyL2 (read g) B R →
    SpatialGevreyL2 (read (f+g)) (A+B) R ∧ SpatialGevreyL2 (read (f-g)) (A+B) R := by
  intro S Ω slice read sf sg gf gg
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have smooth {u : SpaceTime × ℝ → E} (su : ContDiffOn ℝ ∞ u Ω) : ContDiffOn ℝ ∞ (slice u) S :=
    (orderedDerivativeWithin_contDiffOn ho su α).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
  let neg := -ContinuousLinearMap.id ℝ E
  have plus : EqOn (slice (f+g)) (fun z => slice f z+slice g z) S := fun z hz =>
    orderedDerivativeWithin_add_eq ho sf sg α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
  have minus : EqOn (slice (f-g)) (fun z => slice f z-slice g z) S := by
    intro z hz
    have he : (z,θ) ∈ Ω := ⟨hz,mem_univ θ⟩
    have rep : f-g = f+(neg ∘ g) := funext fun y => sub_eq_add_neg _ _
    change orderedDerivativeWithin Ω α (f-g) (z,θ) = _
    rw [rep,orderedDerivativeWithin_add_eq ho sf (neg.contDiff.comp_contDiffOn sg) α he,
      Pi.add_apply,orderedDerivativeWithin_map ho sg neg α he]
    exact (sub_eq_add_neg _ _).symm
  have transfer (u : SpaceTime × ℝ → E) (h : SpaceTime → E) (eq : EqOn (slice u) h S) :
      read u = (fun x => orderedDerivativeWithin S d h (t,x)) := funext fun x =>
    orderedDerivativeWithin_congr_eqOn eq d (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  rw [transfer _ _ plus,transfer _ _ minus]
  exact ⟨closedWord_add_spatial_grade hT t d (slice f) (slice g) (smooth sf) (smooth sg) gf gg,
    closedWord_sub_spatial_grade hT t d (slice f) (slice g) (smooth sf) (smooth sg) gf gg⟩

end ChaplyginBlowup.Seed
