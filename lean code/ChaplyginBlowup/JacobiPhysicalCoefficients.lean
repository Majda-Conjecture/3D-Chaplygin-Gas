import ChaplyginBlowup.LagrangianMassTransport
import ChaplyginBlowup.LagrangianChangeOfVariables
import ChaplyginBlowup.AcousticMassTransport
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! The signed curvature coefficient of the Chaplygin displacement equation. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

/-- Chaplygin enthalpy with the normalisation used in the manuscript. -/
def chaplyginEnthalpy (ρ : SpaceTime → ℝ) (z : SpaceTime) : ℝ :=
  (1 - ((ρ z)⁻¹) ^ 2) / 2

/-- The actual off-shell momentum residual, with the enthalpy gradient. -/
def momentumResidual (ρ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : Space :=
  materialDerivative v v z + spatialGradient (chaplyginEnthalpy ρ) z

/-- The undrifted coefficient multiplying the displacement. -/
def jacobiCurvature (ρ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : Space →L[ℝ] Space :=
  velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z +
    relativeMassResidual ρ v z • velocityJacobian v z -
    velocityJacobian (momentumResidual ρ v) z

/-- The coefficient used in the manuscript's one-sided curvature inequality. -/
def effectiveJacobiCurvature (ρ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) :
    Space →L[ℝ] Space :=
  let A := velocityJacobian v z
  let E := velocityJacobian (momentumResidual ρ v) z
  velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) z +
    (relativeMassResidual ρ v z / 2) • (A + A.adjoint) -
    (1 / 2 : ℝ) • (E + E.adjoint)

theorem jacobiCurvature_quadratic_eq (ρ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime)
    (q : Space) :
    ⟪jacobiCurvature ρ v z q, q⟫ = ⟪effectiveJacobiCurvature ρ v z q, q⟫ := by
  have h (A : Space →L[ℝ] Space) : ⟪A.adjoint q, q⟫ = ⟪A q, q⟫ :=
    (adjoint_inner_left A q q).trans (real_inner_comm _ _)
  simp only [jacobiCurvature, effectiveJacobiCurvature, add_apply, sub_apply, smul_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left, h]
  ring

theorem jacobiCurvature_contDiffOn {U : Set SpaceTime} (hU : IsOpen U)
    {ρ : SpaceTime → ℝ} {v : SpaceTime → Space} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hv : ContDiffOn ℝ ∞ v U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0) :
    ContDiffOn ℝ ∞ (jacobiCurvature ρ v) U := by
  have hh : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hg := spatialGradient_contDiffOn hU hh
  have he : ContDiffOn ℝ ∞ (momentumResidual ρ v) U := (materialDerivative_contDiffOn hU hv hv).add hg
  have hγ := relativeMassResidual_contDiffOn hU hρ hv hρ₀
  exact ((velocityJacobian_contDiffOn hU hg).add (hγ.smul (velocityJacobian_contDiffOn hU hv))).sub
    (velocityJacobian_contDiffOn hU he)

/-- Positive pulled-back mass gives preservation of Lebesgue-null sets for
the same flow, allowing coefficients that are only essentially bounded. -/
theorem quasiMeasurePreserving_flowLift_volume {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hpres : MeasurePreserving (flowLift X) (slabMassMeasure T (lagrangianMass X ρ)) (slabMassMeasure T ρ))
    (hwm : AEMeasurable (lagrangianMass X ρ) (slabVolume T))
    (hwp : ∀ᵐ z ∂slabVolume T, 0 < lagrangianMass X ρ z) :
    Measure.QuasiMeasurePreserving (flowLift X) (slabVolume T) (slabVolume T) := by
  have hwm' := ENNReal.measurable_ofReal.comp_aemeasurable hwm
  have hwp' : ∀ᵐ z ∂slabVolume T, (ENNReal.ofReal ∘ lagrangianMass X ρ) z ≠ 0 :=
    hwp.mono fun _ hz => (ENNReal.ofReal_pos.mpr hz).ne'
  exact hpres.quasiMeasurePreserving.mono (withDensity_absolutelyContinuous' hwm' hwp')
    (withDensity_absolutelyContinuous _ _)

end ChaplyginBlowup.Acoustic
