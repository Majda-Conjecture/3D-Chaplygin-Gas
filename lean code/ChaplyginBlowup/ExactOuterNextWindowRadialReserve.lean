import ChaplyginBlowup.ChildSpatialRadialFromOuterUpdate
import ChaplyginBlowup.ExactSeedWindowRestriction
import ChaplyginBlowup.ExactOuterNextPacketWindow

/-! Propagate the physical spatial envelope on the shorter closed packet
window using the actual update and its measured moment on the seed clock. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The old envelope is measured on the parent's own packet window and
the increment on its supplied budget clock. Both fourth-moment factors
decrease on restriction to the next window. -/
theorem spatial_radial_envelope_on_next_packet_window
    {μ z K cost Tbudget : ℝ} {q n : ℕ} {oldBudget increment : ℝ≥0∞}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
    (step : ExactOuterLayerUpdate q K cost parent child)
    (solves : SolvesOn parent.flow parent.nextPacketStop)
    (inside : child.nextPacketStop < parent.nextPacketStop)
    (clock : child.nextPacketStop ≤ Tbudget)
    (old : SeedSpatialRadialEnvelope parent.nextPacketStop oldBudget parent.flow)
    (meas : Measurable step.envelope) (mono : AntitoneOn step.envelope (Ioi 0)) :
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    eLpNorm step.envelope 1 ν+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm step.envelope 4 ν ≤ increment →
    SeedSpatialRadialEnvelope child.nextPacketStop (oldBudget+increment) child.flow := by
  intro ν price
  let T := child.nextPacketStop
  obtain ⟨B,hB,anti,non,integrable,base,point⟩ := old.restrict_time inside.le
  have endTime : child.target+6*outerSlowWidth z (n+1)/μ = parent.nextPacketStop := by
    rw [step.nextTarget]
    rfl
  have before : T < child.target+6*outerSlowWidth z (n+1)/μ := inside.trans_eq endTime.symm
  have factor := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal clock) (by norm_num : (0:ℝ) ≤ 3/4)
  have shortPrice : eLpNorm step.envelope 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm step.envelope 4 ν ≤ increment :=
    (add_le_add le_rfl (mul_le_mul' factor le_rfl)).trans price
  exact exists_spatial_radial_envelope_of_increment solves child.solves inside before (le_refl T)
    B step.envelope hB anti non integrable meas mono step.nonnegative step.integrable point
    (fun t x => step.radialGradient t ⟨t.2.1,t.2.2.trans_lt before⟩ x) (add_le_add base shortPrice)

end ChaplyginBlowup.Seed
