import ChaplyginBlowup.SeedClosedTimeFiniteSum
import ChaplyginBlowup.SeedTransverseMeanFieldsFromProfiles

/-! Add the incoming, mean and transverse velocities after taking the
ordered physical derivatives. The mean is independent of the angle. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem completed_velocity_mixed_slice {T R A B C : ℝ} (hT : 0 < T)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) (P κ : SpaceTime × ℝ → Space) (L : SpaceTime → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let d := List.replicate i ((1,0):SpaceTime)
    let read (U : SpaceTime × ℝ → Space) (x : Space) :=
      orderedDerivativeWithin S d (fun z => orderedDerivativeWithin Ω α U (z,θ)) (t,x)
    ContDiffOn ℝ ∞ P Ω → ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ L S →
    SpatialGevreyL2 (read P) A R →
    SpatialGevreyL2 (read (fun e => L e.1)) B R →
    SpatialGevreyL2 (read κ) C R →
    SpatialGevreyL2 (read (fun e => P e+L e.1+κ e)) (A+B+C) R := by
  intro S Ω α d read sP sκ sL p mean k
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  let slice (U : SpaceTime × ℝ → Space) (z : SpaceTime) := orderedDerivativeWithin Ω α U (z,θ)
  have smooth {U : SpaceTime × ℝ → Space} (sU : ContDiffOn ℝ ∞ U Ω) : ContDiffOn ℝ ∞ (slice U) S :=
    (orderedDerivativeWithin_contDiffOn ho sU α).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
  have add {U V : SpaceTime × ℝ → Space} {H K : ℝ} (sU : ContDiffOn ℝ ∞ U Ω) (sV : ContDiffOn ℝ ∞ V Ω)
      (gU : SpatialGevreyL2 (read U) H R) (gV : SpatialGevreyL2 (read V) K R) :
      SpatialGevreyL2 (read (U+V)) (H+K) R := by
    have eq : EqOn (slice (U+V)) (fun z => slice U z+slice V z) S :=
      fun z hz => orderedDerivativeWithin_add_eq ho sU sV α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
    have word : read (U+V) = fun x => orderedDerivativeWithin S d (fun z => slice U z+slice V z) (t,x) :=
      funext fun x => orderedDerivativeWithin_congr_eqOn eq d (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [word]
    exact closedWord_add_spatial_grade hT t d (slice U) (slice V) (smooth sU) (smooth sV) gU gV
  have sl : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => L e.1) Ω :=
    sL.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  exact add (sP.add sl) sκ (add sP sl p mean) k

end ChaplyginBlowup.Seed
