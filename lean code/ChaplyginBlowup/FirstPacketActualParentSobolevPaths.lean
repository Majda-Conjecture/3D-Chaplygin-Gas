import ChaplyginBlowup.OuterSeedActualFirstRay
import ChaplyginBlowup.ExactSeedClosedBackgroundPaths
import ChaplyginBlowup.ClosedBackgroundSobolevRestriction
import ChaplyginBlowup.OuterJointClosedBackgroundPath

/-! The actual first parent retains the closed Sobolev inputs of its
own Newton graph on the first packet's shorter time window. -/

noncomputable section
open Set MeasureTheory
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

/-- Construct the background trace and both all-order closed Sobolev
paths from the same retained parent graph, on the actual first window. -/
theorem FirstOuterSeedState.closed_parent_sobolev_inputs
    {T Tseed freq R G B : ℝ} {b : ℕ} {f : Flow}
    (state : FirstOuterSeedState true T Tseed freq R G b f B)
    (hT : 0 < T) (hWindow : T ≤ Tseed) (hG : 1 ≤ G) :
    ∃ Bg : List Space → Trace T EnergySpace,
      (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) ∧
      (∀ t : Icc (0:ℝ) T, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => flowSoundField f (t,x)) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (fun z : SpaceTime => (f.ρ z.1 z.2)⁻¹) 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT (Function.uncurry f.v) 0) := by
  obtain ⟨N,U,_,⟨graph⟩⟩ := state.parent.graph
  obtain ⟨⟨C⟩,⟨V⟩⟩ := graph.closed_background_paths hG
  obtain ⟨joint⟩ := exists_joint_closed_background_path
    (C.restrict_time hT hWindow) (V.restrict_time hT hWindow)
  exact ⟨joint.value,joint.valueSpatial,fun t => by simpa only [sub_zero,flowSoundField] using joint.represents t,
    ⟨C.restrict_time hT hWindow⟩,⟨V.restrict_time hT hWindow⟩⟩

end ChaplyginBlowup.Seed
