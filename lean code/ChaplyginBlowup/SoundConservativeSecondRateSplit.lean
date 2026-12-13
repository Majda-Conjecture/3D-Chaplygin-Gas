import ChaplyginBlowup.SoundConservativeFluxTrace

/-! The actual differentiated rate splits into the two differentiated
products and one copy of the time derivative of the exterior source. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem soundConservativeRateTrace_add_source_twoProducts {T : ℝ}
    (F B₁ B₂ : List Space → Trace T EnergySpace)
    (A₁ A₂ : Fin 3 → List Space → Trace T EnergySpace) (w : List Space) :
    soundConservativeRateTrace (fun l => F l+(B₁ l+B₂ l)) (fun j l => A₁ j l+A₂ j l) w =
      F w+soundConservativeRateTrace B₁ A₁ w+soundConservativeRateTrace B₂ A₂ w := by
  apply ContinuousMap.ext
  intro t
  simp only [soundConservativeRateTrace,ContinuousMap.add_apply,ContinuousMap.sum_apply,Finset.sum_add_distrib]
  abel

end ChaplyginBlowup.Acoustic
