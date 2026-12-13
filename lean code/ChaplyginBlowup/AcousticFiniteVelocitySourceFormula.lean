import ChaplyginBlowup.AcousticFiniteWeightFeedback
import ChaplyginBlowup.AcousticPhysicalFeedbackDecomposition

/-! Separate the actual velocity source so the highest velocity and
mass residual coefficients can use mixed finite Sobolev products. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem weightedVelocityAcousticSource_eq_weight_add_gamma_sub_jacobian
    (a R : ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
    (z : SpaceTime) (u : Space) :
    weightedVelocityAcousticSource a R c γ v z (energyPairMap (0,u)) =
      acousticWeightFeedback a R c v z (energyPairMap (0,u)) +
        vectorDriftMap (γ z) (energyPairMap (0,u)) +
        pressureSkewMap ((2:ℝ) • velocityJacobian v z) (energyPairMap (0,u)) := by
  rw [weightedVelocityAcousticSource_apply,acousticWeightFeedback_apply]
  let L := conjugatingLogGradient a R z.2
  let b := ⟪v z,L⟫
  change energyPairMap (-c z*⟪L,u⟫,
      (((γ z+b) • ContinuousLinearMap.id ℝ Space)-(2:ℝ) • velocityJacobian v z) u) =
    energyPairMap (b*0-c z*⟪L,u⟫,b • u-(c z*0) • L) +
      energyPairMap (0,γ z • u) + -energyPairMap (0,((2:ℝ) • velocityJacobian v z) u)
  rw [← map_neg,← map_add,← map_add]
  apply congrArg energyPairMap
  apply Prod.ext
  · simp only [mul_zero,zero_sub,neg_mul,Prod.mk_add_mk,Prod.neg_mk,add_zero,neg_zero]
  · simp only [mul_zero,zero_smul,sub_zero,Prod.mk_add_mk,Prod.neg_mk,sub_apply,smul_apply,id_apply,add_smul]
    abel

end ChaplyginBlowup.Acoustic
