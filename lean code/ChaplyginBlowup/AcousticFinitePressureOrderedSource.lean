import ChaplyginBlowup.AcousticFinitePressureData
import ChaplyginBlowup.AcousticPressureCommutatorIdentity

/-! The differentiated physical pressure equation with the density
commutator at the finite order used in (3.64). -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 7500000 in
/-- Recover the ordered pressure source using only the density derivatives
through the target order. The commutator acts on the actual raw forcing
minus its projected gradient. -/
theorem AcousticFinitePressureSpatialData.orderedMassSource {T κ : ℝ} {n : ℕ}
    {ρ : ℝ → Space → ℝ} {hρ : ∀ t, MemLp (ρ t) ∞ (volume : Measure Space)}
    {A : ∀ l : List Space, l.length ≤ n → MemLp (fun z : SpaceTime =>
      orderedDerivative l (densityOperator (ρ z.1)) z.2) ∞ (labelSlabMeasure T)}
    {S : Variables ℝ} {F : spaceFirstL2 T}
    (Y : AcousticFinitePressureSpatialData T n κ ρ hρ A S F)
    (hPos : ∀ᵐ z ∂labelSlabMeasure T, ρ z.1 z.2 ≠ 0)
    (l : List Space) (hl : l.length ≤ n) :
    let C (z : SpaceTime) := densityOperator (fun x => (ρ z.1 x)⁻¹) z.2
    ∀ (hC : MemLp C ∞ (labelSlabMeasure T)),
    let D := piolaSlabMultiplierTo n A
    let E := spatialWeakCommutator D (fun j => Y.raw j-Y.gradient j) l
    let L := (slabSpatialSlices T).symm
    let J := (spaceFirstSlabEquiv T).symm (Y.raw l+spaceFirstSlabMultiplier hC E)
    IsMassSource (timeMeasure T) ρ (J : SpaceTime → Space) (Y.potential l) ∧
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        J (t,x) = L (Y.raw l) t x+(ρ t x)⁻¹ • L E t x := by
  intro C hC D E L J
  have hRep : ∀ᵐ t ∂timeMeasure T, (fun x => (Y.potential l).q (t,x)) =ᵐ[volume]
      L (Y.gradient l) t := by
    filter_upwards [Y.gradient_represents l] with t ht
    filter_upwards [ht] with x hx
    exact hx.symm
  have hD₀ : D [] = spaceFirstSlabMultiplier (A [] (Nat.zero_le n)) := by
    simp only [D,piolaSlabMultiplierTo,List.length_nil,dif_pos (Nat.zero_le n)]
  have hEq := (Y.density_equation l hl).2
  change ∀ᵐ t ∂timeMeasure T,
    (gradientSpace (volume : Measure Space)).starProjection
        (spatialCoefficientL2 (densityOperator_memLp (hρ t)) (L (Y.gradient l) t)) =
      (gradientSpace (volume : Measure Space)).starProjection (L (D [] (Y.raw l)+E) t) at hEq
  rw [hD₀] at hEq
  exact isMassSource_of_slabEquation_with_densityRemainder ρ hρ hPos
    (Y.raw l) (Y.gradient l) E (Y.potential l) (Y.sobolev l hl) hRep
    (A [] (Nat.zero_le n)) hC hEq

end ChaplyginBlowup.Acoustic
