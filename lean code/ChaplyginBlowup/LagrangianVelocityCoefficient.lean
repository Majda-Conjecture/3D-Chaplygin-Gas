import ChaplyginBlowup.LagrangianMassOperatorBounds
import ChaplyginBlowup.LagrangianFlowBounds

/-! Time transport for the actual square-root-mass and flow coefficient. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

/-- The coefficient sending a Piola velocity to its mass-normalised pullback. -/
def massScaledFlowJacobian (X : SpaceTime → Space) (ρ : SpaceTime → ℝ) (z : SpaceTime) :
    Space →L[ℝ] Space :=
  (Real.sqrt (lagrangianMass X ρ z))⁻¹ • velocityJacobian X z

/-- The drift in the time derivative of the mass-scaled flow differential. -/
def halfResidualVelocityJacobian (v : SpaceTime → Space) (γ : SpaceTime → ℝ) (y : SpaceTime) :
    Space →L[ℝ] Space :=
  velocityJacobian v y - (γ y / 2) • 1

theorem massScaledFlowJacobian_hasDerivAt {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ γ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMass : EqOn (materialDerivative v ρ) (fun y => (γ y - spatialDivergence v y) * ρ y) U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O) (hw : 0 < lagrangianMass X ρ (t, a)) :
    HasDerivAt (fun s => massScaledFlowJacobian X ρ (s, a))
      (halfResidualVelocityJacobian v γ (flowLift X (t, a)) * massScaledFlowJacobian X ρ (t, a)) t := by
  let b := γ (flowLift X (t, a)) / 2
  let m := (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹
  let A := velocityJacobian v (flowLift X (t, a))
  let F := velocityJacobian X (t, a)
  have hm := inverseSqrtMass_hasDerivAt hO hU hX hv hρ hmap hflow hMass ht hw
  have hF := flowJacobian_hasDerivAt hO hU hX hv hmap hflow ht
  have h := hm.smul hF
  change HasDerivAt (fun s => massScaledFlowJacobian X ρ (s, a)) (m • (A * F) + (-b * m) • F) t at h
  change HasDerivAt _ ((A - b • 1) * (m • F)) t
  have he : (A - b • 1) * (m • F) = m • (A * F) + (-b * m) • F := by
    apply ContinuousLinearMap.ext
    intro p
    change (A - b • 1) (m • F p) = m • A (F p) + (-b * m) • F p
    rw [sub_apply, smul_apply, one_apply_eq_self, map_smul, smul_smul, neg_mul, neg_smul,
      sub_eq_add_neg]
  rwa [he]

/-- Mass scaling and the inverse differential give a genuine left inverse. -/
theorem massScaledFlowJacobian_inverse_apply {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    {z : SpaceTime} (hw : 0 < lagrangianMass X ρ z) (hF : IsUnit (velocityJacobian X z))
    (p : Space) :
    Real.sqrt (lagrangianMass X ρ z) •
      inverseFlowJacobian X z (massScaledFlowJacobian X ρ z p) = p := by
  let w := Real.sqrt (lagrangianMass X ρ z)
  let F := velocityJacobian X z
  have hw₀ : w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  change w • (Ring.inverse F) (w⁻¹ • F p) = p
  rw [map_smul, smul_smul, mul_inv_cancel₀ hw₀, one_smul]
  change (Ring.inverse F * F) p = p
  rw [Ring.inverse_mul_cancel _ hF, one_apply_eq_self]

end ChaplyginBlowup.Acoustic
