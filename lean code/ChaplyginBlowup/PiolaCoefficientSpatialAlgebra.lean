import ChaplyginBlowup.LagrangianPiolaForms
import ChaplyginBlowup.LagrangianVelocityCoefficient
import ChaplyginBlowup.SpatialOperatorEntries

/-! Write the actual Piola coefficients in terms of the mass-scaled
differential. Transfer products and adjoints to Euclidean matrix
coordinates for the tame product estimate. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup

def spatialMatrixEntryProduct :
    SpatialMatrixEntries →L[ℝ] SpatialMatrixEntries →L[ℝ] SpatialMatrixEntries := by
  let R := Space →L[ℝ] Space
  let E := SpatialMatrixEntries
  let P : (R →L[ℝ] R) →L[ℝ] R →L[ℝ] E := compL ℝ R R E spatialOperatorEntries
  let Q : (R →L[ℝ] E) →L[ℝ] E →L[ℝ] E := (compL ℝ E R E).flip spatialMatrixAction
  exact (Q.comp (P.comp (compL ℝ Space Space Space))).comp spatialMatrixAction

def spatialMatrixEntryAdjoint : SpatialMatrixEntries →L[ℝ] SpatialMatrixEntries :=
  spatialOperatorEntries.comp ((ContinuousLinearMap.adjoint
    (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearMap.comp spatialMatrixAction)

theorem spatialMatrixAction_entries (A : Space →L[ℝ] Space) :
    spatialMatrixAction (spatialOperatorEntries A) = A :=
  ContinuousLinearMap.ext (spatialMatrixAction_entries_apply A)

@[simp] theorem spatialMatrixEntryProduct_of_operators (A B : Space →L[ℝ] Space) :
    spatialMatrixEntryProduct (spatialOperatorEntries A) (spatialOperatorEntries B) =
      spatialOperatorEntries (A*B) := by
  change spatialOperatorEntries
    ((spatialMatrixAction (spatialOperatorEntries A)).comp
      (spatialMatrixAction (spatialOperatorEntries B))) = _
  rw [spatialMatrixAction_entries,spatialMatrixAction_entries] <;> rfl

@[simp] theorem spatialMatrixEntryAdjoint_of_operator (A : Space →L[ℝ] Space) :
    spatialMatrixEntryAdjoint (spatialOperatorEntries A) = spatialOperatorEntries A.adjoint := by
  change spatialOperatorEntries (spatialMatrixAction (spatialOperatorEntries A)).adjoint = _
  rw [spatialMatrixAction_entries]

namespace Acoustic

private theorem inverse_sqrt_mul_inverse_sqrt {w : ℝ} (hw : 0 ≤ w) :
    (Real.sqrt w)⁻¹*(Real.sqrt w)⁻¹ = w⁻¹ := by
  rw [← mul_inv,Real.mul_self_sqrt hw]

theorem piolaKinetic_eq_massScaledGram {w : ℝ} (hw : 0 ≤ w) (F : Space →L[ℝ] Space) :
    let N := (Real.sqrt w)⁻¹ • F
    piolaKinetic w F = N.adjoint*N := by
  intro N
  let A : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  change w⁻¹ • (A F).comp F = (A ((Real.sqrt w)⁻¹ • F)).comp ((Real.sqrt w)⁻¹ • F)
  rw [map_smul,smul_comp,comp_smul,smul_smul,inverse_sqrt_mul_inverse_sqrt hw]

theorem piolaVelocityCoefficient_eq_massScaled {w : ℝ} (hw : 0 ≤ w)
    (F A : Space →L[ℝ] Space) (b : ℝ) :
    let N := (Real.sqrt w)⁻¹ • F
    piolaVelocityCoefficient w F A b = (N.adjoint*(A-A.adjoint+b • 1)*N).adjoint := by
  intro N
  let J : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  let M := A-J A+b • (1 : Space →L[ℝ] Space)
  change w⁻¹ • J (((J F).comp M).comp F) =
    J (((J ((Real.sqrt w)⁻¹ • F)).comp M).comp ((Real.sqrt w)⁻¹ • F))
  rw [J.map_smul,smul_comp,smul_comp,comp_smul,smul_smul,inverse_sqrt_mul_inverse_sqrt hw,J.map_smul]

theorem lagrangianMass_eq_perturbationProduct (X : SpaceTime → Space)
    (ρ : SpaceTime → ℝ) (t : ℝ) (a : Space) :
    let r := ρ (flowLift X (t,a))-1
    let d := (Piola.jacobian (fun b => X (t,b)) a).det-1
    lagrangianMass X ρ (t,a)-1 = (1+r)*(1+d)-1 := by
  intro r d
  dsimp only [lagrangianMass,r,d]
  ring

end Acoustic

end ChaplyginBlowup
