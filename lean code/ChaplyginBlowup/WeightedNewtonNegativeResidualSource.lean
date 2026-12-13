import ChaplyginBlowup.WeightedNewtonLinearStepIdentity

/-! The physical pair read from the negative weighted residual has the
original negative residual as both of its components on the closed slab. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 6900000 in
theorem physicalSource_eq_neg_soundResidual_of_trace
    {T : ℝ} (a R : ℝ) (N : Trace T EnergySpace)
    (v : SpaceTime → Space) (c f : SpaceTime → ℝ) (F : SpaceTime → Space)
    (hN : ∀ t : Icc (0:ℝ) T, (N t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x •
        energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1))
    (hSource : ∀ t : Icc (0:ℝ) T, ((-N) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (conjugatingWeight a R x*f (t,x),conjugatingWeight a R x • F (t,x)))
    (hf : ∀ t : Icc (0:ℝ) T, Continuous (fun x => f (t,x)))
    (hF : ∀ t : Icc (0:ℝ) T, Continuous (fun x => F (t,x)))
    (hRes : ∀ t : Icc (0:ℝ) T, Continuous (fun x => soundResidual v c (t,x))) :
    ∀ (t : Icc (0:ℝ) T) x, (F (t,x),f (t,x)) = -soundResidual v c (t,x) := by
  intro t x
  let L (y : Space) : Space × ℝ := (F (t,y),f (t,y))
  let S (y : Space) : Space × ℝ := soundResidual v c (t,y)
  have hEq : L =ᵐ[volume] -S := by
    filter_upwards [hN t,hSource t,Lp.coeFn_neg (N t)] with y hN hSrc hNeg
    change (-N t : EnergySpace) y = -N t y at hNeg
    change (-N t : EnergySpace) y =
      energyPairMap (conjugatingWeight a R y*f (t,y),conjugatingWeight a R y • F (t,y)) at hSrc
    rw [hNeg,hN,← smul_neg,← map_neg] at hSrc
    let χ := conjugatingWeight a R y
    change χ • energyPairMap (-(S y).2,-(S y).1) = χ • energyPairMap ((L y).2,(L y).1) at hSrc
    have hFibre := congrArg (fun w : AcousticFibre => χ⁻¹ • w) hSrc
    have hχ : χ ≠ 0 := (conjugatingWeight_pos a R y).ne'
    simp only [smul_smul,inv_mul_cancel₀ hχ,one_smul] at hFibre
    change L y = -(S y)
    exact Prod.ext
      (congrArg (fun w : AcousticFibre => w.snd) hFibre.symm)
      (congrArg (fun w : AcousticFibre => w.fst) hFibre.symm)
  exact congrFun (Measure.eq_of_ae_eq hEq ((hF t).prodMk (hf t)) (hRes t).neg) x

end ChaplyginBlowup.Acoustic
