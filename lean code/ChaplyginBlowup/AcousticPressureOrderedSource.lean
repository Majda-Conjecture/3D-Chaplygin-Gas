import ChaplyginBlowup.AcousticWeightedPressureReadout
import ChaplyginBlowup.AcousticPressureCommutatorIdentity

/-! The differentiated physical pressure solves the same density
projection with the exact Leibniz commutator in its vector source. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev Variational

set_option maxHeartbeats 5900000 in
theorem AcousticPressureSpatialData.orderedMassSource {T κ : ℝ} {n : ℕ}
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T}
    (Y : AcousticPressureSpatialData T n κ ρ hρ A S F)
    (hPos : ∀ᵐ z ∂labelSlabMeasure T, ρ z.1 z.2 ≠ 0)
    (l : List Space) (hl : l.length ≤ n) :
    let C (z : SpaceTime) := densityOperator (fun x => (ρ z.1 x)⁻¹) z.2
    ∀ (hC : MemLp C ∞ (labelSlabMeasure T)),
    let D (j : List Space) := spaceFirstSlabMultiplier (A j)
    let E := spatialWeakCommutator D (fun j => Y.raw j-Y.gradient j) l
    let L := (slabSpatialSlices T).symm
    let J := (spaceFirstSlabEquiv T).symm (Y.raw l+spaceFirstSlabMultiplier hC E)
    IsMassSource (timeMeasure T) ρ (J : SpaceTime → Space) (Y.potential l) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        J (t,x) = L (Y.raw l) t x+(ρ t x)⁻¹ • L E t x := by
  intro C hC D E L J
  have hRep : ∀ᵐ t ∂timeMeasure T, (fun x => (Y.potential l).q (t,x)) =ᵐ[volume]
      (slabSpatialSlices T).symm (Y.gradient l) t := by
    filter_upwards [Y.gradient_represents l] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm
  exact isMassSource_orderedPressure_of_slabEquation ρ hρ hPos Y.raw Y.gradient l
    (Y.potential l) (Y.sobolev l hl) hRep
    A hC (Y.density_equation l hl).2

end ChaplyginBlowup.Acoustic
