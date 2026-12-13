import ChaplyginBlowup.PiolaJacobiSourceSlices
import ChaplyginBlowup.SlabLipschitzCoefficientDifference

/-!
The two differentiated source multipliers are built from the actual
mass-scaled Jacobian and the transposed velocity derivative.
-/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem piolaJacobiSourceSlabCoefficients {T : ℝ} {X v : SpaceTime → Space}
    {ρ : SpaceTime → ℝ} (U J : SlabEndomorphism T)
    (hU : ActsAsSlabCoefficient U.adjoint (fun z => (massScaledFlowJacobian X ρ z).adjoint))
    (hJ : ActsAsSlabCoefficient J.adjoint (fun z => (velocityJacobian v (flowLift X z)).adjoint)) :
    ActsAsSlabCoefficient (U.adjoint.comp J.adjoint) (fun z =>
      (massScaledFlowJacobian X ρ z).adjoint.comp (velocityJacobian v (flowLift X z)).adjoint) :=
  slabCoefficient_comp hU hJ

set_option maxHeartbeats 5200000 in
theorem exists_slabCoefficientDerivativeMultipliers {T : ℝ} (n : ℕ)
    (C : List Space → SpaceTime → Space →L[ℝ] Space)
    (hC : ∀ l : List Space, l.length ≤ n → MemLp (C l) ∞ (labelSlabMeasure T))
    (hM : ∀ l : List Space, l.length ≤ n → StronglyMeasurable (C l))
    (hReg : ∀ l : List Space, l.length < n → ∀ e : Space, ∃ M : ℝ≥0,
      (∀ᵐ t ∂timeMeasure T, LipschitzWith M (fun a : Space => C l (t,a))) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
        C (e::l) (t,a) = fderiv ℝ (fun x : Space => C l (t,x)) a e)) :
    ∃ P : List Space → spaceFirstL2 T →L[ℝ] spaceFirstL2 T,
      (∀ l : List Space, ∀ hl : l.length ≤ n, P l = spaceFirstSlabMultiplier (hC l hl)) ∧
      ∀ (l : List Space), l.length < n → ∀ (e : Space) (x : spaceFirstL2 T),
        Tendsto (fun k => spatialDifferenceCommutator e (differenceStep k) (P l) x)
          atTop (𝓝 (P (e::l) x)) := by
  let P (l : List Space) : spaceFirstL2 T →L[ℝ] spaceFirstL2 T :=
    if hl : l.length ≤ n then spaceFirstSlabMultiplier (hC l hl) else 0
  have hP (l : List Space) (hl : l.length ≤ n) : P l = spaceFirstSlabMultiplier (hC l hl) := by
    simp only [P,dif_pos hl]
  refine ⟨P,hP,?_⟩
  intro l hl e x
  obtain ⟨M,hLip,hSlope⟩ := hReg l hl e
  have hle : (e::l).length ≤ n := hl
  obtain ⟨hc,hEst⟩ := slabLipschitzCoefficient_commutator_bounds (hC l hl.le) (hM l hl.le)
    (hM (e::l) hle) hLip e hSlope
  rw [hP l hl.le,hP (e::l) hle]
  exact (hEst x).2

end ChaplyginBlowup.Acoustic
