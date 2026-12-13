import ChaplyginBlowup.LagrangianVelocityCoefficient
import ChaplyginBlowup.LagrangianTestPullback
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smoothness of the actual coefficient fields used in the time change of variables. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

/-- Invertibility of the flow differential gives local smooth inversion. -/
theorem inverseFlowJacobian_contDiffOn {O : Set SpaceTime} (hO : IsOpen O) {X : SpaceTime → Space}
    (hX : ContDiffOn ℝ ∞ X O) (hJ : ∀ z ∈ O, IsUnit (velocityJacobian X z)) :
    ContDiffOn ℝ ∞ (inverseFlowJacobian X) O := by
  intro z hz
  obtain ⟨u, hu⟩ := hJ z hz
  have hInv := contDiffAt_ringInverse ℝ (n := (∞ : ℕ∞ω)) u
  rw [hu] at hInv
  exact (hInv.comp z ((velocityJacobian_contDiffOn hO hX).contDiffAt
    (hO.mem_nhds hz))).contDiffWithinAt

/-- Positivity of the true pulled-back mass makes its inverse square root smooth. -/
theorem inverseSqrtMass_contDiffOn {O U : Set SpaceTime} (hO : IsOpen O)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hmap : MapsTo (flowLift X) O U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z) :
    ContDiffOn ℝ ∞ (fun z => (Real.sqrt (lagrangianMass X ρ z))⁻¹) O :=
  ((lagrangianMass_contDiffOn hO hX hρ hmap).sqrt (fun z hz => (hw z hz).ne')).inv
    (fun z hz => (Real.sqrt_pos.mpr (hw z hz)).ne')

theorem massScaledFlowJacobian_contDiffOn {O U : Set SpaceTime} (hO : IsOpen O)
    {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} (hX : ContDiffOn ℝ ∞ X O)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hmap : MapsTo (flowLift X) O U)
    (hw : ∀ z ∈ O, 0 < lagrangianMass X ρ z) : ContDiffOn ℝ ∞ (massScaledFlowJacobian X ρ) O :=
  (inverseSqrtMass_contDiffOn hO hX hρ hmap hw).smul (velocityJacobian_contDiffOn hO hX)

end ChaplyginBlowup.Acoustic
