import ChaplyginBlowup.SoundLinearizationFromResidualTrace

/-! If the Chapter 3 solve uses the negative actual residual, its
linearized trace is exactly the Newton increment equation. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 3900000 in
theorem weightedSoundLinearStep_eq_neg_of_physicalEquation
    {T : ℝ} (a R : ℝ) (N D : Trace T EnergySpace)
    (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hN : ∀ t : Icc (0:ℝ) T, (N t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x •
        energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1))
    (hD : ∀ t : Icc (0:ℝ) T, (D t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x •
        energyPairMap ((soundLinearization v c w s (t,x)).2,(soundLinearization v c w s (t,x)).1))
    (hSolve : ∀ (t : Icc (0:ℝ) T) x, soundLinearization v c w s (t,x) = -soundResidual v c (t,x)) :
    D = -N := by
  apply ContinuousMap.ext
  intro t
  change D t = -(N t)
  apply Lp.ext
  filter_upwards [hN t,hD t,Lp.coeFn_neg (N t)] with x hN hD hNeg
  change (-N t : EnergySpace) x = -N t x at hNeg
  rw [hD,hNeg,hN,hSolve]
  change conjugatingWeight a R x • energyPairMap (-((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1)) = _
  rw [map_neg,smul_neg]

end ChaplyginBlowup.Acoustic
