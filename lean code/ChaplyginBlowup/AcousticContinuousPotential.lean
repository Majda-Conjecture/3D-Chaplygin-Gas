import ChaplyginBlowup.AcousticGradientConstraint
import ChaplyginBlowup.OrdinarySource
import ChaplyginBlowup.TimeSobolevTrace

/-! An acoustic energy trace determines a continuous actual L⁶ potential. -/

noncomputable section

open MeasureTheory

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

theorem exists_continuousPotential_of_energyTrace {T : ℝ}
    (u : Trace T EnergySpace) (hu : ∀ t, u t ∈ AcousticGradientConstraint) :
    ∃ ψ : Trace T Potential, ∀ t,
      (ψ t,acousticVectorL2 (u t)) ∈ homogeneousSpace (volume : Measure Space) := by
  let g (t : Set.Icc (0 : ℝ) T) : gradientSpace (volume : Measure Space) :=
    ⟨acousticVectorL2 (u t),(mem_acousticGradientConstraint_iff (u t)).mp (hu t)⟩
  have hg : Continuous g := (acousticVectorL2.continuous.comp u.continuous).subtype_mk _
  let ψ : Trace T Potential := ⟨fun t => Helmholtz.potentialOf (g t),potentialOf_continuous.comp hg⟩
  exact ⟨ψ,fun t => potentialOf_mem (g t)⟩

end ChaplyginBlowup.Acoustic
