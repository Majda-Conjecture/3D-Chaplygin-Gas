import ChaplyginBlowup.LagrangianMassTransport
import Mathlib.Analysis.Normed.Operator.Banach

/-! The time derivative of the Piola transform of the displacement equals the Piola transform of the velocity in the Jacobi equation with two sources. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff Matrix Topology

namespace ChaplyginBlowup.Acoustic

private def matrixOfOperator :
    (Space →L[ℝ] Space) ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  (Module.End.toContinuousLinearMap (𝕜 := ℝ) Space).symm.trans
    (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)

private theorem matrixOfOperator_jacobian {X : SpaceTime → Space} {z : SpaceTime}
    (hX : DifferentiableAt ℝ X z) :
    matrixOfOperator (velocityJacobian X z) =
      Piola.jacobian (fun b => X (z.1, b)) z.2 := by
  have hf : DifferentiableAt ℝ (fun b => X (z.1, b)) z.2 :=
    hX.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  exact (Piola.jacobian_eq_matrix hf).symm

private theorem matrixOfOperator_inverse (L : Space →L[ℝ] Space) :
    matrixOfOperator (Ring.inverse L) = (matrixOfOperator L)⁻¹ := by
  rw [Matrix.nonsing_inv_eq_ringInverse]
  by_cases hL : IsUnit L
  · have hp : matrixOfOperator L * matrixOfOperator (Ring.inverse L) = 1 := by
      rw [← map_mul, Ring.mul_inverse_cancel _ hL, map_one]
    have hu := hL.map matrixOfOperator
    simpa only [hp, mul_one] using
      (Ring.inverse_mul_cancel_left _ (matrixOfOperator (Ring.inverse L)) hu).symm
  · have hm : ¬ IsUnit (matrixOfOperator L) := fun h => hL ((isUnit_map_iff _ _).mp h)
    rw [Ring.inverse_non_unit _ hL, Ring.inverse_non_unit _ hm, map_zero]

/-- The inverse spatial differential as a continuous linear operator. -/
def inverseFlowJacobian (X : SpaceTime → Space) (z : SpaceTime) : Space →L[ℝ] Space :=
  Ring.inverse (velocityJacobian X z)

theorem inverseFlowJacobian_eq_inverseAction {X : SpaceTime → Space} {z : SpaceTime}
    (hX : DifferentiableAt ℝ X z) (y : Space) :
    inverseFlowJacobian X z y = Piola.inverseAction (fun b => X (z.1, b)) z.2 y := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hc (L : Space →L[ℝ] Space) :
      (matrixOfOperator L) *ᵥ (fun i => y i) = (fun i => L y i) := by
    have hrepr (x : Space) : (⇑(b.repr x) : Fin 3 → ℝ) = fun i => x i := by
      funext i
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).coe_toBasis_repr_apply x i).trans rfl
    change LinearMap.toMatrix b b L.toLinearMap *ᵥ (fun i => y i) = _
    rw [← hrepr y, ← hrepr (L y)]
    exact LinearMap.toMatrix_mulVec_repr b b L.toLinearMap y
  have h := (hc (inverseFlowJacobian X z)).symm
  rw [inverseFlowJacobian, matrixOfOperator_inverse, matrixOfOperator_jacobian hX] at h
  exact (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).injective h

theorem flowJacobian_isUnit {X : SpaceTime → Space} {z : SpaceTime}
    (hX : DifferentiableAt ℝ X z)
    (hJ : (Piola.jacobian (fun b => X (z.1, b)) z.2).det ≠ 0) :
    IsUnit (velocityJacobian X z) := by
  rw [← isUnit_map_iff matrixOfOperator, matrixOfOperator_jacobian hX,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact hJ

private theorem hasDerivAt_inverse_of_mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {F : ℝ → R} {A : R} {t : ℝ}
    (hf : HasDerivAt F (A * F t) t) (hJ : IsUnit (F t)) :
    HasDerivAt (fun s => Ring.inverse (F s)) (-(Ring.inverse (F t) * A)) t := by
  obtain ⟨u, hu⟩ := hJ
  have hR := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hR
  have hi := hR.comp_hasDerivAt t hf
  change HasDerivAt (fun s => Ring.inverse (F s)) (-(↑u⁻¹ * (A * F t) * ↑u⁻¹)) t at hi
  have he : -(↑u⁻¹ * (A * F t) * ↑u⁻¹) = -(Ring.inverse (F t) * A) := by
    rw [← hu, Ring.inverse_unit]
    simp [mul_assoc]
  rwa [he] at hi

theorem inverseFlowJacobian_hasDerivAt_of_contDiffTwo
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 1 v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O)
    (hJ : IsUnit (velocityJacobian X (t, a))) :
    HasDerivAt (fun s => inverseFlowJacobian X (s, a))
      (-(inverseFlowJacobian X (t, a) * velocityJacobian v (flowLift X (t, a)))) t := by
  let J := velocityJacobian X (t, a)
  let A := velocityJacobian v (flowLift X (t, a))
  have hf : HasDerivAt (fun s => velocityJacobian X (s, a)) (A * J) t := by
    have hd := ((jacobian_contDiffOn_one_of_two hO hX).contDiffAt
      (hO.mem_nhds ht)).differentiableAt one_ne_zero
    have h := hasDerivAt_timeSlice (z := (t, a)) hd
    rwa [flowJacobian_time_of_contDiffTwo hO hU hX hv hmap hflow ht] at h
  exact hasDerivAt_inverse_of_mul hf hJ

section Flow

variable {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)

include hO hU hX hv hmap hflow in
theorem inverseFlowJacobian_hasDerivAt {t : ℝ} {a : Space} (ht : (t, a) ∈ O)
    (hJ : IsUnit (velocityJacobian X (t, a))) :
    HasDerivAt (fun s => inverseFlowJacobian X (s, a))
      (-(inverseFlowJacobian X (t, a) * velocityJacobian v (flowLift X (t, a)))) t :=
  inverseFlowJacobian_hasDerivAt_of_contDiffTwo hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (by simp)) hmap hflow ht hJ

include hO hU hX hv hmap hflow in
/-- For the actual Piola displacement, the time derivative is the same Piola
transform of the Eulerian velocity `(D + γ) ξ - (∇v) ξ`. -/
theorem piolaDisplacement_hasDerivAt {ρ γ : SpaceTime → ℝ}
    (hρ : ContDiffOn ℝ ∞ ρ U)
    (hMass : EqOn (materialDerivative v ρ) (fun z => (γ z - spatialDivergence v z) * ρ z) U)
    {ξ : SpaceTime → Space} (hξ : ContDiffOn ℝ ∞ ξ U)
    {t : ℝ} {a : Space} (ht : (t, a) ∈ O)
    (hJ : (Piola.jacobian (fun b => X (t, b)) a).det ≠ 0) :
    let u (z : SpaceTime) :=
      materialDerivative v ξ z + γ z • ξ z - velocityJacobian v z (ξ z)
    HasDerivAt (fun s => lagrangianMass X ρ (s, a) •
        Piola.inverseAction (fun b => X (s, b)) a (ξ (flowLift X (s, a))))
      (lagrangianMass X ρ (t, a) •
        Piola.inverseAction (fun b => X (t, b)) a (u (flowLift X (t, a)))) t := by
  intro u
  have hXd (z : SpaceTime) (hz : z ∈ O) : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hI := inverseFlowJacobian_hasDerivAt hO hU hX hv hmap hflow ht
    (flowJacobian_isUnit (hXd _ ht) hJ)
  have hξw := lagrangianDisplacement_hasDerivAt hO hU hX hv hρ hmap hflow hMass hξ ht
  have h := hI.clm_apply hξw
  let z := flowLift X (t, a)
  let P := inverseFlowJacobian X (t, a)
  let A := velocityJacobian v z
  let w := lagrangianMass X ρ (t, a)
  have he :
      (-(P * A)) (w • ξ z) + P (w • (materialDerivative v ξ z + γ z • ξ z)) =
        w • P (u z) := by
    change -P (A (w • ξ z)) + P (w • (materialDerivative v ξ z + γ z • ξ z)) =
      w • P (materialDerivative v ξ z + γ z • ξ z - A (ξ z))
    simp only [map_smul, map_sub, smul_sub]
    abel
  change HasDerivAt _ ((-(P * A)) (w • ξ z) +
    P (w • (materialDerivative v ξ z + γ z • ξ z))) t at h
  rw [he, show P (u z) = _ from inverseFlowJacobian_eq_inverseAction (hXd _ ht) _] at h
  apply h.congr_of_eventuallyEq
  have hs : ∀ᶠ s : ℝ in 𝓝 t, (s, a) ∈ O :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hO.mem_nhds ht)
  filter_upwards [hs] with s hs
  rw [map_smul, inverseFlowJacobian_eq_inverseAction (hXd _ hs)]

end Flow

end ChaplyginBlowup.Acoustic
