import ChaplyginBlowup.AcousticDriveLinearTrace

/-! The zero-drive case of the actual estimate used in the coupled inverse. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Dyadic

local notation "Forcing" T => JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space)

theorem zero_drive_energy_of_combined_estimate
    {T : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v : SpaceTime → Space} {C P : ℝ}
    (hMixed : ∀ (g : Forcing T) (J : SpaceTime → Space),
      MemLp J 2 ((timeMeasure T).prod (volume : Measure Space)) →
      ∀ Z : AcousticDriveSolution T hT c v (fun z => c z^2*(g z).fst) (fun z => (g z).snd+J z),
        (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤
          ENNReal.ofReal C*((1+ENNReal.ofReal P)*(ENNReal.ofReal T)^(1/2:ℝ)*‖g‖ₑ+
            ENNReal.ofReal P*sourceNorm (timeMeasure T) J))
    (Z : AcousticDriveSolution T hT c v 0 0) :
    (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t)+localEnergy (timeMeasure T) Z.state.size ≤ 0 := by
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let g : Forcing T := 0
  have h₀ : (g : SpaceTime → AcousticFibre) =ᵐ[μ] 0 := Lp.coeFn_zero AcousticFibre 2 μ
  have hp : (0 : SpaceTime → ℝ) =ᵐ[μ] fun z => c z^2*(g z).fst := by
    filter_upwards [h₀] with z hz
    change g z = 0 at hz
    have hF : (0 : AcousticFibre).fst = 0 := (WithLp.fstL 2 ℝ ℝ Space).map_zero
    simp only [Pi.zero_apply,hz,hF,mul_zero]
  have hq : (0 : SpaceTime → Space) =ᵐ[μ] fun z => (g z).snd+(0 : SpaceTime → Space) z := by
    filter_upwards [h₀] with z hz
    change g z = 0 at hz
    have hS : (0 : AcousticFibre).snd = 0 := (WithLp.sndL 2 ℝ ℝ Space).map_zero
    simp only [Pi.zero_apply,hz,hS,zero_add]
  let Y := Z.congr_rhs hp hq
  have h := hMixed g 0 (MemLp.zero : MemLp (0 : SpaceTime → Space) 2 μ) Y
  have hJ : sourceNorm (timeMeasure T) (0 : SpaceTime → Space) = 0 := by simp [sourceNorm,shellL2]
  simpa only [Y,AcousticDriveSolution.congr_rhs,g,enorm_zero,hJ,mul_zero,add_zero] using h

end ChaplyginBlowup.Acoustic
