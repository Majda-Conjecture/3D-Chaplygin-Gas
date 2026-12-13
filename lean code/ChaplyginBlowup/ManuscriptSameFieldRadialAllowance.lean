import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry

/-! A stronger radial envelope for the same field can be retained with the
original quantitative particle flow and coercivity. -/

noncomputable section

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 8000000 in
theorem ManuscriptNewtonTrialLowGeometry.exists_sameFlow_with_radialAllowance
    {T d D ν Cinv κ₀ Qmax ε₁ ε₂ C dLow Bphys G a R : ℝ} {bLin : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg BgRadial : List Space → Trace T EnergySpace}
    (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε₂ C dLow Bphys G a R bLin c v Bg)
    (radial : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε₁ C dLow Bphys G a R bLin c v BgRadial) :
    ∃ g' : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε₁ C dLow Bphys G a R bLin c v Bg,
      g'.X = g.X ∧ g'.Y = g.Y ∧ g'.coercivity = g.coercivity ∧
        g'.flow_bound = g.flow_bound ∧ g'.envelope = radial.envelope := by
  let result : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε₁ C dLow Bphys G a R bLin c v Bg :=
    { g with
      envelope := radial.envelope
      envelope_measurable := radial.envelope_measurable
      envelope_antitone := radial.envelope_antitone
      envelope_nonnegative := radial.envelope_nonnegative
      time_derivatives := radial.time_derivatives
      space_derivatives := radial.space_derivatives
      envelope_small := radial.envelope_small
      derivative_mass_envelope := radial.derivative_mass_envelope
      mass_envelope := radial.mass_envelope
      envelope_cap := radial.envelope_cap
      envelope_bounded := radial.envelope_bounded
      envelope_moment := radial.envelope_moment }
  exact ⟨result,rfl,rfl,rfl,rfl,rfl⟩

end ChaplyginBlowup.Acoustic
