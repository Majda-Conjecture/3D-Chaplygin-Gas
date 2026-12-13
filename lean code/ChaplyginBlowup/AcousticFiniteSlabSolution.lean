import ChaplyginBlowup.AcousticFiniteProjectedFeedback
import ChaplyginBlowup.AcousticSoundSlabDensity

/-! The actual finite acoustic solution on a translated slab, retaining
its original forcing, mass projection and weak equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Data read from a constructed finite acoustic solution. Each source
identity refers to its own trace and the same original mass projection. -/
structure FiniteAcousticSlabSolution {T : ℝ} (S : SymmetricSlabCoefficients T AcousticFibre)
    (m : ℕ) (a R : ℝ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (E : List Space → TimeL2 T EnergySpace) (x : EnergySpace) {b d : ℝ}
    (hb : 0 ≤ b) (hd : 0 < d) (hbd : b+d ≤ T) where
  densityMemLp : ∀ s, MemLp (acousticSlabDensity c b d hd.le s) ∞ (volume : Measure Space)
  projection : TimeL2 d SpatialL2 →L[ℝ] TimeL2 d SpatialL2
  massEquation : IsTimeMassGradientProjection (acousticSlabDensity c b d hd.le) densityMemLp projection
  rawExternal : List Space → TimeL2 d EnergySpace
  rawExternal_derivatives : HasTimeL2SpatialWeakDerivativesTo m rawExternal
  rawExternal_restriction : ∀ l, (rawExternal l : ℝ → EnergySpace) =ᵐ[timeMeasure d] fun s => E l (b+s)
  spatialTrace : List Space → Trace d EnergySpace
  spatialDerivatives : ∀ t, HasSpatialWeakDerivativesTo m (fun l => spatialTrace l t)
  initial : spatialTrace [] (leftEndpoint hd.le) = x
  external : List Space → TimeL2 d EnergySpace
  external_derivatives : HasTimeL2SpatialWeakDerivativesTo m external
  external_projected : external [] = acousticProjectedSource projection (rawExternal [])
  feedback : List Space → TimeL2 d EnergySpace
  feedback_actual : IsFiniteSymmetricAcousticFeedback hd m a R b c v projection spatialTrace feedback
  evolution : (S.onTimeSubinterval hb hbd).IsWeakEvolution ⊤ x ((external+feedback) [])
    (traceToLp hd.le (spatialTrace []))

end ChaplyginBlowup.Acoustic
