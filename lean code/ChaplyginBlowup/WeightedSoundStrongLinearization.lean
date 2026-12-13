import ChaplyginBlowup.SoundMeanLinearization
import ChaplyginBlowup.AcousticLinearConjugation
import ChaplyginBlowup.SoundWeightedQuadratic

/-! The closed strong rate equation of the weighted inverse is exactly
the original linearized sound system, with the original exterior force. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Newtonian

set_option maxHeartbeats 14000000 in
theorem weighted_soundLinearization_eq_weightedPrincipalProducts
    (a R : ℝ) {v w : SpaceTime → Space} {c σ : SpaceTime → ℝ} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hc : DifferentiableAt ℝ c z) (hσ : DifferentiableAt ℝ σ z) :
    let χ (y : SpaceTime) := conjugatingWeight a R y.2
    let Z (y : SpaceTime) := energyPairMap (c y,v y)
    let W (y : SpaceTime) := energyPairMap (σ y,w y)
    let U (y : SpaceTime) := χ y • W y
    let g := conjugatingLogGradient a R
    let Rlin := soundLinearization v c w σ z
    χ z • energyPairMap (Rlin.2,Rlin.1) =
      fderiv ℝ U z (1,0)-
        (∑ i : Fin 3, (soundPrincipal (axis i) (Z z)
          (fderiv ℝ U z (spatialDirection i)-(g z.2 i) • U z)+
          soundPrincipal (axis i) (U z) (fderiv ℝ Z z (spatialDirection i)))) := by
  intro χ Z W U g Rlin
  have hχ : DifferentiableAt ℝ χ z :=
    ((conjugatingWeight_contDiff a R).comp contDiff_snd).differentiable (by simp) z
  have hW : DifferentiableAt ℝ W z :=
    (energyPairMap.hasFDerivAt.comp z (hσ.hasFDerivAt.prodMk hw.hasFDerivAt)).differentiableAt
  have hU (d : SpaceTime) : fderiv ℝ U z d =
      χ z • fderiv ℝ W z d+(χ z*⟪g z.2,d.2⟫) • W z := by
    change fderiv ℝ (fun y => χ y • W y) z d = _
    rw [fderiv_fun_smul hχ hW,add_apply,smul_apply,smulRight_apply]
    exact congrArg (fun b : ℝ => χ z • fderiv ℝ W z d+b • W z)
      (fderiv_spatial_conjugatingWeight a R z d)
  have hT : fderiv ℝ U z (1,0) = χ z • fderiv ℝ W z (1,0) := by
    rw [hU]
    simp
  have hX (i : Fin 3) :
      fderiv ℝ U z (spatialDirection i)-(g z.2 i) • U z =
        χ z • fderiv ℝ W z (spatialDirection i) := by
    rw [hU]
    change χ z • fderiv ℝ W z (spatialDirection i)+(χ z*⟪g z.2,axis i⟫) • W z-
      (g z.2 i) • (χ z • W z) = _
    rw [inner_axis,smul_smul,mul_comm (g z.2 i) (χ z),add_sub_cancel_right]
  have hL : χ z • linearSoundLower Z z (W z) =
      ∑ i : Fin 3, soundPrincipal (axis i) (U z) (fderiv ℝ Z z (spatialDirection i)) := by
    simp only [linearSoundLower,sum_apply,flip_apply,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change χ z • soundPrincipal (axis i) (W z) (fderiv ℝ Z z (spatialDirection i)) =
      soundPrincipal (axis i) (χ z • W z) (fderiv ℝ Z z (spatialDirection i))
    rw [map_smul,smul_apply]
  rw [← soundLinearization_symmetric_equation hv hw hc hσ,smul_sub,smul_sub,hL,← hT,
    Finset.smul_sum,Finset.sum_add_distrib]
  have hP : (∑ i : Fin 3, χ z • soundPrincipal (axis i) (Z z) (fderiv ℝ W z (spatialDirection i))) =
      ∑ i : Fin 3, soundPrincipal (axis i) (Z z)
        (fderiv ℝ U z (spatialDirection i)-(g z.2 i) • U z) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hX,map_smul]
  rw [hP]
  abel

end ChaplyginBlowup.Acoustic
