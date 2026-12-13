import ChaplyginBlowup.WeightedNewtonLinearStepIdentity
import ChaplyginBlowup.ClosedSlabParity

/-! Close the interior physical increment equation in the continuous
residual trace at both time endpoints. -/

noncomputable section

open Set Filter MeasureTheory

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 4300000 in
theorem weightedSoundLinearStep_eq_neg_of_interiorEquation
    {T : ℝ} (hT : 0 < T) (a R : ℝ) (N D : Trace T EnergySpace)
    (v w : SpaceTime → Space) (c s : SpaceTime → ℝ)
    (hN : ∀ t : Icc (0:ℝ) T, (t : ℝ) ∈ Ioo 0 T →
      (N t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x •
        energyPairMap ((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1))
    (hD : ∀ t : Icc (0:ℝ) T, (t : ℝ) ∈ Ioo 0 T →
      (D t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x •
        energyPairMap ((soundLinearization v c w s (t,x)).2,(soundLinearization v c w s (t,x)).1))
    (hSolve : ∀ t ∈ Ioo (0:ℝ) T, ∀ x,
      soundLinearization v c w s (t,x) = -soundResidual v c (t,x)) :
    D = -N := by
  have hInterior : EqOn (traceExtension hT.le D) (traceExtension hT.le (-N)) (Ioo 0 T) := by
    intro t ht
    let u : Icc 0 T := ⟨t,Ioo_subset_Icc_self ht⟩
    have hp : projIcc 0 T hT.le t = u := projIcc_of_mem _ u.property
    simp only [traceExtension,hp,ContinuousMap.neg_apply]
    apply Lp.ext
    filter_upwards [hN u ht,hD u ht,Lp.coeFn_neg (N u)] with x hNx hDx hNeg
    change (-N u : EnergySpace) x = -N u x at hNeg
    rw [hDx,hNeg,hNx,hSolve t ht x]
    change conjugatingWeight a R x • energyPairMap (-((soundResidual v c (t,x)).2,(soundResidual v c (t,x)).1)) = _
    rw [map_neg,smul_neg]
  have hClosed := eqOn_Icc_of_eqOn_Ioo_of_continuousOn hT
    (D.continuous.comp continuous_projIcc).continuousOn
    ((-N).continuous.comp continuous_projIcc).continuousOn hInterior
  apply ContinuousMap.ext
  intro t
  simpa only [traceExtension,Function.comp_apply,projIcc_of_mem _ t.property,Subtype.eta] using hClosed t.property

end ChaplyginBlowup.Acoustic
