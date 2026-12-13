import ChaplyginBlowup.LagrangianVelocityTrace
import ChaplyginBlowup.L2BochnerFubini

/-! The square-root mass change of variables in the Bochner time space. -/

noncomputable section

open MeasureTheory
open scoped Interval ENNReal

namespace ChaplyginBlowup.Acoustic

/-- The time slices of the normalised velocity have precisely the original
Eulerian (L^2) mass energy. -/
theorem sqrtMassVelocity_bochner_energy {T : ℝ} (hT : 0 ≤ T)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ))
      (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z)
    {r : SpaceTime → Space} (hr : MemLp r 2 (slabMassMeasure T ρ)) :
    let g (z : SpaceTime) := Real.sqrt (lagrangianMass X ρ z) • r (flowLift X z)
    ∃ u : TimeSobolev.TimeL2 T (Lp Space 2 (volume : Measure Space)),
      (u : ℝ → Lp Space 2 (volume : Measure Space)) =ᵐ[TimeSobolev.timeMeasure T] l2Slice volume g ∧
        ‖u‖ ^ 2 = ∫ y, ‖r y‖ ^ 2 ∂slabMassMeasure T ρ := by
  intro g
  have hRaw := sqrtMassVelocity_energy hpres hwm hwp hr
  have hmem : MemLp g 2 ((TimeSobolev.timeMeasure T).prod (volume : Measure Space)) := by
    rw [← slabVolume_eq_prod]
    exact hRaw.1
  have h := l2Slice_energy hmem
  refine ⟨h.1.toLp _, h.1.coeFn_toLp, ?_⟩
  calc
    _ = ∫ t in 0..T, ‖l2Slice volume g t‖ ^ 2 :=
      TimeSobolev.timeL2_norm_sq_of_ae hT h.1.coeFn_toLp
    _ = ∫ z, ‖g z‖ ^ 2 ∂slabVolume T := by
      rw [intervalIntegral.integral_of_le hT, slabVolume_eq_prod]
      exact h.2
    _ = _ := hRaw.2

end ChaplyginBlowup.Acoustic
