import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.SoundNewtonRemainder

/-! The mean profile uses the actual linearization at the background
sound field. Its principal part is the same symmetric acoustic operator;
the other term is multiplication by the true spatial background jets. -/

noncomputable section

open ContinuousLinearMap

namespace ChaplyginBlowup.Acoustic

private def toSoundFibre (r : Space × ℝ) : AcousticFibre := energyPairMap (r.2,r.1)

private theorem toSoundFibre_add (a b : Space × ℝ) :
    toSoundFibre (a+b) = toSoundFibre a+toSoundFibre b := by
  unfold toSoundFibre
  rw [← map_add]
  rfl

def linearSoundLower (Z : SpaceTime → AcousticFibre) (z : SpaceTime) :
    AcousticFibre →L[ℝ] AcousticFibre :=
  ∑ i : Fin 3, (soundPrincipal (axis i)).flip (fderiv ℝ Z z (spatialDirection i))

theorem linearSoundLower_norm_le (Z : SpaceTime → AcousticFibre) (z : SpaceTime) :
    ‖linearSoundLower Z z‖ ≤ ∑ i : Fin 3, (2*‖axis i‖)*‖fderiv ℝ Z z (spatialDirection i)‖ := by
  unfold linearSoundLower
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  refine ((soundPrincipal (axis i)).flip.le_opNorm _).trans ?_
  rw [opNorm_flip]
  exact mul_le_mul_of_nonneg_right (soundPrincipal_norm_le (axis i)) (norm_nonneg _)

private def symmetricSoundResidual (Z : SpaceTime → AcousticFibre) (z : SpaceTime) : AcousticFibre :=
  fderiv ℝ Z z (1,0) - ∑ i : Fin 3, soundPrincipal (axis i) (Z z) (fderiv ℝ Z z (spatialDirection i))

private theorem symmetricSoundResidual_eq {v : SpaceTime → Space} {c : SpaceTime → ℝ} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hc : DifferentiableAt ℝ c z) :
    symmetricSoundResidual (fun y => energyPairMap (c y,v y)) z =
      toSoundFibre (soundResidual v c z) := by
  let Z (y : SpaceTime) := energyPairMap (c y,v y)
  have hEquiv : soundPerturbation v c = fun y => Z y-soundRest := by
    funext y
    change energyPairMap (c y-1,v y) = energyPairMap (c y,v y)-energyPairMap (1,0)
    rw [← map_sub]
    simp only [Prod.mk_sub_mk,sub_zero]
  have hRest : soundRest+(Z z-soundRest) = Z z := by abel
  have h := soundPerturbation_symmetric_equation hv hc
  simpa only [symmetricSoundResidual,toSoundFibre,hEquiv,fderiv_sub_const,hRest,spatialDirection] using h

private theorem symmetricSoundResidual_add_cross {Z W : SpaceTime → AcousticFibre} {z : SpaceTime}
    (hZ : DifferentiableAt ℝ Z z) (hW : DifferentiableAt ℝ W z) :
    symmetricSoundResidual (Z+W) z - symmetricSoundResidual Z z - symmetricSoundResidual W z =
      -(∑ i : Fin 3, soundPrincipal (axis i) (Z z) (fderiv ℝ W z (spatialDirection i))) -
        linearSoundLower Z z (W z) := by
  unfold symmetricSoundResidual linearSoundLower
  simp only [fderiv_add hZ hW,Pi.add_apply,add_apply,map_add,flip_apply,
    sum_apply,Finset.sum_add_distrib]
  abel

private theorem soundResidual_quad_and_time {w : SpaceTime → Space} {σ : SpaceTime → ℝ} {z : SpaceTime}
    (hw : DifferentiableAt ℝ w z) (hσ : DifferentiableAt ℝ σ z) :
    toSoundFibre (soundResidual w σ z) =
      fderiv ℝ (fun y => energyPairMap (σ y,w y)) z (1,0)+
        toSoundFibre (soundQuadraticResidual w σ z) := by
  have hDecomp : (1,w z) = ((1,0) : SpaceTime)+(0,w z) := by simp
  have hW := (energyPairMap.hasFDerivAt.comp z (hσ.hasFDerivAt.prodMk hw.hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => energyPairMap (σ y,w y)) z = _ at hW
  rw [hW,comp_apply]
  change energyPairMap ((soundResidual w σ z).2,(soundResidual w σ z).1) =
    energyPairMap (fderiv ℝ σ z (1,0),fderiv ℝ w z (1,0))+
      energyPairMap ((soundQuadraticResidual w σ z).2,(soundQuadraticResidual w σ z).1)
  rw [← map_add]
  apply congrArg energyPairMap
  apply Prod.ext
  · change fderiv ℝ σ z (1,w z) - σ z*spatialDivergence w z =
      fderiv ℝ σ z (1,0)+(fderiv ℝ σ z (0,w z)-σ z*spatialDivergence w z)
    rw [hDecomp,map_add]
    ring
  · change fderiv ℝ w z (1,w z) - σ z • spatialGradient σ z =
      fderiv ℝ w z (1,0)+(velocityJacobian w z (w z)-σ z • spatialGradient σ z)
    rw [velocityJacobian_apply hw]
    unfold directional
    rw [hDecomp,map_add]
    abel

theorem soundQuadraticResidual_symmetric_equation
    {w : SpaceTime → Space} {σ : SpaceTime → ℝ} {z : SpaceTime}
    (hw : DifferentiableAt ℝ w z) (hσ : DifferentiableAt ℝ σ z) :
    let Z (y : SpaceTime) := energyPairMap (σ y,w y)
    let R := soundQuadraticResidual w σ z
    energyPairMap (R.2,R.1) =
      -(∑ i : Fin 3, soundPrincipal (axis i) (Z z) (fderiv ℝ Z z (spatialDirection i))) := by
  intro Z R
  change toSoundFibre R = _
  have h := symmetricSoundResidual_eq hw hσ
  have hq := soundResidual_quad_and_time hw hσ
  change symmetricSoundResidual Z z = toSoundFibre (soundResidual w σ z) at h
  change toSoundFibre (soundResidual w σ z) = fderiv ℝ Z z (1,0)+toSoundFibre R at hq
  rw [← h,symmetricSoundResidual,sub_eq_add_neg] at hq
  exact (add_left_cancel hq).symm

set_option maxHeartbeats 5100000 in
theorem soundLinearization_symmetric_equation
    {v w : SpaceTime → Space} {c σ : SpaceTime → ℝ} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hc : DifferentiableAt ℝ c z) (hσ : DifferentiableAt ℝ σ z) :
    let Z (x : SpaceTime) := energyPairMap (c x,v x)
    let W (x : SpaceTime) := energyPairMap (σ x,w x)
    let R := soundLinearization v c w σ z
    fderiv ℝ W z (1,0) - (∑ i : Fin 3,
      soundPrincipal (axis i) (Z z) (fderiv ℝ W z (spatialDirection i))) -
        linearSoundLower Z z (W z) = energyPairMap (R.2,R.1) := by
  intro Z W R
  have hZ : DifferentiableAt ℝ Z z := energyPairMap.differentiableAt.comp z (hc.prodMk hv)
  have hW : DifferentiableAt ℝ W z := energyPairMap.differentiableAt.comp z (hσ.prodMk hw)
  have hAdd : Z+W = fun y => energyPairMap (c y+σ y,v y+w y) := by
    funext y
    change energyPairMap (c y,v y)+energyPairMap (σ y,w y) = _
    rw [← map_add]
    rfl
  have hQ := soundResidual_quad_and_time hw hσ
  have hR := congrArg toSoundFibre (soundResidual_add_eq hv hw hc hσ)
  rw [toSoundFibre_add,toSoundFibre_add] at hR
  have hSum := symmetricSoundResidual_eq (v := fun y => v y+w y) (c := fun y => c y+σ y)
    (hv.fun_add hw) (hc.fun_add hσ)
  have hBase : symmetricSoundResidual Z z = toSoundFibre (soundResidual v c z) :=
    symmetricSoundResidual_eq hv hc
  have hInc : symmetricSoundResidual W z = toSoundFibre (soundResidual w σ z) :=
    symmetricSoundResidual_eq hw hσ
  change _ = toSoundFibre R
  calc
    _ = fderiv ℝ W z (1,0) +
        (symmetricSoundResidual (Z+W) z - symmetricSoundResidual Z z - symmetricSoundResidual W z) := by
      rw [symmetricSoundResidual_add_cross hZ hW]
      abel
    _ = _ := by
      rw [hAdd,hSum,hBase,hInc,hR,hQ]
      change _ = toSoundFibre R
      dsimp only [R]
      abel

end ChaplyginBlowup.Acoustic
