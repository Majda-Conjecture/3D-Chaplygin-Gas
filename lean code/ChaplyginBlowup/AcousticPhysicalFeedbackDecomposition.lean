import ChaplyginBlowup.AcousticFixedFeedback

/-! Exact decompositions of the two physical coefficients in the
pressure source. The fixed weight is separated from the perturbation. -/

noncomputable section

open ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def vectorDriftMap : ℝ →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  ((compL ℝ AcousticFibre Space AcousticFibre) (energyPairMap.comp (inr ℝ ℝ Space))).comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (WithLp.sndL 2 ℝ ℝ Space))

def pressureSkewMap : (Space →L[ℝ] Space) →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  -((compL ℝ AcousticFibre Space AcousticFibre) (energyPairMap.comp (inr ℝ ℝ Space))).comp
    ((compL ℝ AcousticFibre Space Space).flip (WithLp.sndL 2 ℝ ℝ Space))

set_option maxHeartbeats 4000000 in
theorem pressureFeedback_perturbation (a R : ℝ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) :
    let g := conjugatingLogGradient a R z.2
    weightedKineticPressureFeedback a R c v z-staticPressureFeedbackMap g =
      vectorDriftMap ⟪v z,g⟫+pressureSkewMap (velocitySkew v z)+
        staticPressureFeedbackMap ((c z^3-1) • g) := by
  intro g
  rw [← weightedKineticPressureFeedback_static a R z]
  apply ContinuousLinearMap.ext
  intro w
  let A := weightedPressureOperator a R c v z (w.fst,w.snd)
  let B := weightedPressureOperator a R (fun _ => 1) (fun _ => 0) z (w.fst,w.snd)
  change energyPairMap (0,A)-energyPairMap (0,B) = energyPairMap (0,⟪v z,g⟫ • w.snd)+
    -energyPairMap (0,velocitySkew v z w.snd)+ -energyPairMap (0,w.fst • ((c z^3-1) • g))
  simp only [← map_neg,← map_add,← map_sub]
  apply congrArg energyPairMap
  apply Prod.ext
  · simp
  · change A-B = ⟪v z,g⟫ • w.snd+ -(velocitySkew v z w.snd)+ -(w.fst • ((c z^3-1) • g))
    have h : A-B = ⟪v z,g⟫ • w.snd-velocitySkew v z w.snd-((c z^3-1)*w.fst) • g :=
      weightedPressureOperator_sub_static_apply a R c v z w.fst w.snd
    rw [h,smul_smul,mul_comm w.fst]
    abel

set_option maxHeartbeats 4000000 in
theorem velocitySource_perturbation (a R : ℝ) (c γ : SpaceTime → ℝ)
    (v : SpaceTime → Space) (z : SpaceTime) :
    let g := conjugatingLogGradient a R z.2
    weightedVelocityAcousticSource a R c γ v z-staticScalarFeedbackMap g =
      vectorDriftMap (γ z+⟪v z,g⟫)+pressureSkewMap ((2:ℝ) • velocityJacobian v z)+
        staticScalarFeedbackMap ((c z-1) • g) := by
  intro g
  apply ContinuousLinearMap.ext
  intro w
  let D := (γ z+⟪v z,g⟫) • ContinuousLinearMap.id ℝ Space-(2:ℝ) • velocityJacobian v z
  change energyPairMap (-c z*⟪g,w.snd⟫,D w.snd)- -energyPairMap (⟪g,w.snd⟫,0) =
    energyPairMap (0,(γ z+⟪v z,g⟫) • w.snd)+ -energyPairMap (0,((2:ℝ) • velocityJacobian v z) w.snd)+
      -energyPairMap (⟪(c z-1) • g,w.snd⟫,0)
  simp only [← map_neg,← map_add,← map_sub]
  apply congrArg energyPairMap
  apply Prod.ext
  · change -c z*⟪g,w.snd⟫-(-⟪g,w.snd⟫) = 0+(-0:ℝ)-⟪(c z-1) • g,w.snd⟫
    rw [real_inner_smul_left]
    ring
  · change D w.snd-(-0:Space) = (γ z+⟪v z,g⟫) • w.snd+ -(((2:ℝ) • velocityJacobian v z) w.snd) + -0
    simp [D,sub_eq_add_neg]

end ChaplyginBlowup.Acoustic
