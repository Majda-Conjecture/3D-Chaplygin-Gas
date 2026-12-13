import ChaplyginBlowup.LagrangianMassOperatorBounds
import ChaplyginBlowup.LagrangianPiolaTransport

/-! The determinant, mass, and inverse differential of the same particle
flow have one-sided time derivatives at the slab endpoints. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Matrix

namespace ChaplyginBlowup.Acoustic

private theorem hasDerivWithinAt_det_mul {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {I : Set ℝ} {t : ℝ}
    (hF : ∀ i j, HasDerivWithinAt (fun s => F s i j) ((A * F t) i j) I t) :
    HasDerivWithinAt (fun s => (F s).det) (A.trace * (F t).det) I t := by
  have h :=
    (((((hF 0 0).mul (hF 1 1)).mul (hF 2 2)).sub
      (((hF 0 0).mul (hF 1 2)).mul (hF 2 1))).sub
      (((hF 0 1).mul (hF 1 0)).mul (hF 2 2))).add
      (((hF 0 1).mul (hF 1 2)).mul (hF 2 0))
  have h := (h.add (((hF 0 2).mul (hF 1 0)).mul (hF 2 1))).sub
    (((hF 0 2).mul (hF 1 1)).mul (hF 2 0))
  let polynomial (s : ℝ) :=
    F s 0 0 * F s 1 1 * F s 2 2 - F s 0 0 * F s 1 2 * F s 2 1
      - F s 0 1 * F s 1 0 * F s 2 2 + F s 0 1 * F s 1 2 * F s 2 0
      + F s 0 2 * F s 1 0 * F s 2 1 - F s 0 2 * F s 1 1 * F s 2 0
  have hd : HasDerivWithinAt polynomial _ I t := h
  rw [show (fun s => (F s).det) = polynomial from funext fun s => Matrix.det_fin_three (F s)]
  convert hd using 1
  simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_three, Pi.mul_apply]
  ring

private theorem jacobian_eq_columns {q : Space → Space} {a : Space}
    (hq : DifferentiableAt ℝ q a) (i j : Fin 3) :
    Piola.jacobian q a i j = fderiv ℝ q a (axis j) i := by
  rw [Piola.jacobian_eq_matrix hq]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, axis]

/-- Liouville's equation follows directly from the spatially differentiated
particle path equation. The flow can be restricted to a closed time slab. -/
theorem flowDeterminant_hasDerivWithinAt_of_jacobian
    {I : Set ℝ} {X v : SpaceTime → Space} {t : ℝ} {a : Space} (ht : t ∈ I)
    (hX : ∀ s ∈ I, DifferentiableAt ℝ (fun b => X (s,b)) a)
    (hv : DifferentiableAt ℝ (fun b => v (t,b)) (X (t,a)))
    (hF : HasDerivWithinAt (fun s => velocityJacobian X (s,a))
      (velocityJacobian v (flowLift X (t,a))*velocityJacobian X (t,a)) I t) :
    HasDerivWithinAt (fun s => (Piola.jacobian (fun b => X (s,b)) a).det)
      (spatialDivergence v (flowLift X (t,a)) *
        (Piola.jacobian (fun b => X (t,b)) a).det) I t := by
  let Xmat (s : ℝ) := Piola.jacobian (fun b => X (s,b)) a
  let z := flowLift X (t,a)
  let vmat := Piola.jacobian (fun b => v (t,b)) (X (t,a))
  change HasDerivWithinAt (fun s => (Xmat s).det) (spatialDivergence v z*(Xmat t).det) I t
  have htrace : vmat.trace = spatialDivergence v z := by
    simp only [vmat,Matrix.trace,Matrix.diag,jacobian_eq_columns hv,spatialDivergence,divergence,z,flowLift]
  rw [← htrace]
  apply hasDerivWithinAt_det_mul (A := vmat)
  intro i j
  let e : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (axis j))
  have h := e.hasFDerivAt.comp_hasDerivWithinAt t hF
  have he : e (velocityJacobian v z*velocityJacobian X (t,a)) = (vmat*Xmat t) i j := by
    rw [show vmat = _ from Piola.jacobian_eq_matrix hv,
      show Xmat t = _ from Piola.jacobian_eq_matrix (hX t ht),← LinearMap.toMatrix_comp]
    simp [e,velocityJacobian,z,flowLift,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,axis]
  change HasDerivWithinAt (fun s => e (velocityJacobian X (s,a)))
    (e (velocityJacobian v z*velocityJacobian X (t,a))) I t at h
  rw [he] at h
  exact h.congr_of_mem (fun s hs => jacobian_eq_columns (hX s hs) i j) ht

private theorem hasDerivWithinAt_inverse_of_mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] {F : ℝ → R} {A : R} {S : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt F (A * F t) S t) (hJ : IsUnit (F t)) :
    HasDerivWithinAt (fun s => Ring.inverse (F s)) (-(Ring.inverse (F t) * A)) S t := by
  obtain ⟨u, hu⟩ := hJ
  have hR := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hR
  have hi := hR.comp_hasDerivWithinAt t hf
  change HasDerivWithinAt (fun s => Ring.inverse (F s)) (-(↑u⁻¹ * (A * F t) * ↑u⁻¹)) S t at hi
  have he : -(↑u⁻¹ * (A * F t) * ↑u⁻¹) = -(Ring.inverse (F t) * A) := by
    rw [← hu, Ring.inverse_unit]
    simp [mul_assoc]
  rwa [he] at hi

theorem inverseFlowJacobian_hasDerivWithinAt_of_jacobian
    {I : Set ℝ} {X v : SpaceTime → Space} {t : ℝ} {a : Space}
    (hF : HasDerivWithinAt (fun s => velocityJacobian X (s,a))
      (velocityJacobian v (flowLift X (t,a))*velocityJacobian X (t,a)) I t)
    (hInv : IsUnit (velocityJacobian X (t,a))) :
    HasDerivWithinAt (fun s => inverseFlowJacobian X (s,a))
      (-(inverseFlowJacobian X (t,a)*velocityJacobian v (flowLift X (t,a)))) I t :=
  hasDerivWithinAt_inverse_of_mul (F := fun s => velocityJacobian X (s,a))
    (A := velocityJacobian v (flowLift X (t,a))) hF hInv

theorem lagrangianMass_hasDerivWithinAt_of_flowRates
    {I : Set ℝ} {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ} {t : ℝ} {a : Space} (ht : t ∈ I)
    (hX : ∀ s ∈ I, DifferentiableAt ℝ (fun b => X (s,b)) a)
    (hv : DifferentiableAt ℝ (fun b => v (t,b)) (X (t,a)))
    (hPath : HasDerivWithinAt (fun s => X (s,a)) (v (flowLift X (t,a))) I t)
    (hF : HasDerivWithinAt (fun s => velocityJacobian X (s,a))
      (velocityJacobian v (flowLift X (t,a))*velocityJacobian X (t,a)) I t)
    (hρ : HasFDerivWithinAt ρ (fderiv ℝ ρ (flowLift X (t,a)))
      (I ×ˢ (univ : Set Space)) (flowLift X (t,a)))
    (hρne : ρ (flowLift X (t,a)) ≠ 0) :
    HasDerivWithinAt (fun s => lagrangianMass X ρ (s,a))
      (relativeMassResidual ρ v (flowLift X (t,a))*lagrangianMass X ρ (t,a)) I t := by
  let z := flowLift X (t,a)
  have hLift : HasDerivWithinAt (fun s => flowLift X (s,a)) (1,v z) I t :=
    (hasDerivAt_id t).hasDerivWithinAt.prodMk hPath
  have hMap : MapsTo (fun s => flowLift X (s,a)) I (I ×ˢ (univ : Set Space)) :=
    fun s hs => ⟨hs,mem_univ (X (s,a))⟩
  have hEuler : HasDerivWithinAt (fun s => ρ (flowLift X (s,a)))
      (materialDerivative v ρ z) I t := hρ.comp_hasDerivWithinAt t hLift hMap
  have h := hEuler.mul (flowDeterminant_hasDerivWithinAt_of_jacobian ht hX hv hF)
  rw [materialDerivative_eq_of_relativeMassResidual hρne] at h
  convert h using 1 <;> try rfl
  unfold lagrangianMass
  ring

theorem inverseSqrtMass_hasDerivWithinAt_of_massRate
    {I : Set ℝ} {w : ℝ → ℝ} {γ t : ℝ}
    (h : HasDerivWithinAt w (γ*w t) I t) (hw : 0 < w t) :
    HasDerivWithinAt (fun s => (Real.sqrt (w s))⁻¹)
      (-(γ/2)*(Real.sqrt (w t))⁻¹) I t := by
  let r := Real.sqrt (w t)
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  have he : γ*w t/(2*r) = γ/2*r := by
    apply (div_eq_iff (by positivity : 2*r ≠ 0)).mpr
    rw [← Real.sq_sqrt hw.le]
    change γ*r^2 = _
    ring
  have hs : HasDerivWithinAt (fun s => Real.sqrt (w s)) (γ/2*r) I t := by
    rw [← he]
    exact h.sqrt hw.ne'
  have hi := hs.inv hr.ne'
  convert hi using 1 <;> try rfl
  change -(γ/2)*r⁻¹ = -(γ/2*r)/r^2
  field_simp

end ChaplyginBlowup.Acoustic
