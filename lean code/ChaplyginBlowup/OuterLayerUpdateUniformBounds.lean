import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.OuterMachRadialCosts

/-! Use one pair of constants for the same actual comparisons on all
outer stages. The traces and the radial function remain those of the stage. -/

noncomputable section


namespace ChaplyginBlowup.Acoustic

/-- A finite prefix can use the uniform gradient constant and radial
coefficient after the comparison for its actual adjacent layers. -/
def ExactOuterLayerUpdate.with_uniform_bounds
    {μ z K Krad K' Krad' : ℝ} {n q : ℕ}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)}
    (update : ExactOuterLayerUpdate q K (outerLayerRadialCost Krad z n) parent child)
    (hK : K ≤ K') (hR : Krad ≤ Krad') :
    ExactOuterLayerUpdate q K' (outerLayerRadialCost Krad' z n) parent child := by
  have hShear : 0 ≤ outerShearSize z n := by
    cases n with
    | zero => unfold outerShearSize; positivity
    | succ n => exact (Real.exp_pos _).le
  have radial : outerLayerRadialCost Krad z n ≤ outerLayerRadialCost Krad' z n := by
    unfold outerLayerRadialCost
    exact mul_le_mul_of_nonneg_right hR (Real.exp_nonneg _)
  exact {
    nextTarget := update.nextTarget
    velocity := update.velocity
    sound := update.sound
    velocitySpatial := update.velocitySpatial
    soundSpatial := update.soundSpatial
    velocityRep := update.velocityRep
    soundRep := update.soundRep
    historyBound := update.historyBound
    envelope := update.envelope
    integrable := update.integrable
    nonnegative := update.nonnegative
    radialBudget := update.radialBudget.trans radial
    radialGradient := update.radialGradient
    parentAtTarget := update.parentAtTarget
    peak := by
      obtain ⟨E,parentBound,error,split⟩ := update.peak
      exact ⟨E,parentBound.trans (mul_le_mul_of_nonneg_right hK hShear),error,split⟩
  }

end ChaplyginBlowup.Acoustic
