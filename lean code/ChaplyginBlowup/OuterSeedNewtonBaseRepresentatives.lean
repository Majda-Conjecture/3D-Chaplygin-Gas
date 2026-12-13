import ChaplyginBlowup.OuterSeedClosedApproximateRepresentatives
import ChaplyginBlowup.OuterPreparedSeedWeightedGraph

/-! The weighted Newton trace can be read in the actual C² representative
on every closed time slice. -/
noncomputable section
open Set Filter MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

theorem weighted_newton_trace_of_closed_sound_agreement
    {T aw R : ℝ} (U G : SpaceTime → SoundState)
    (agree : EqOn G U (Icc 0 T ×ˢ (univ : Set Space)))
    (trace : Trace T EnergySpace)
    (hTrace : ∀ t : Icc (0:ℝ) T, (trace t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight aw R x • (soundFibreEquiv (U (t,x))-soundRest)) :
    ∀ t : Icc (0:ℝ) T, (trace t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight aw R x • soundPerturbation (fun z => (G z).fst) (fun z => (G z).snd) (t,x) := by
  intro t
  apply (hTrace t).mono
  intro x hx
  rw [hx]
  change conjugatingWeight aw R x • (soundFibreEquiv (U (t,x))-soundRest) =
    conjugatingWeight aw R x • soundPerturbation (fun z => (G z).fst) (fun z => (G z).snd) (t,x)
  rw [← agree (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩)]
  congr 1
  apply (WithLp.equiv 2 (ℝ × Space)).injective
  change ((G (t,x)).snd-1,(G (t,x)).fst-0) = ((G (t,x)).snd-1,(G (t,x)).fst)
  rw [sub_zero]

end ChaplyginBlowup.Seed
