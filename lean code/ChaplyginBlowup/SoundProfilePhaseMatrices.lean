import ChaplyginBlowup.SoundWeightedQuadratic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The actual symbol and the first-profile modulation are linear in
the phase direction, as operators on the sound fibre. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option synthInstance.maxSize 128
set_option backward.isDefEq.respectTransparency false

local instance : NormedAddCommGroup (AcousticFibre →L[ℝ] AcousticFibre) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup (AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre) :=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem acousticExchange_add_direction (a b : Space) :
    acousticExchange (a+b) = acousticExchange a + acousticExchange b := by
  apply ContinuousLinearMap.ext
  intro W
  simp only [add_apply,acousticExchange_apply,inner_add_left,smul_add,← map_add]
  rfl

private theorem acousticExchange_smul_direction (c : ℝ) (b : Space) :
    acousticExchange (c • b) = c • acousticExchange b := by
  apply ContinuousLinearMap.ext
  intro W
  simp only [smul_apply,acousticExchange_apply,real_inner_smul_left,← map_smul,
    Prod.smul_mk,smul_comm W.fst c b,smul_eq_mul]

private def soundPrincipalDirectionLinear :
    Space →ₗ[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre where
  toFun := soundPrincipal
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro U
    apply ContinuousLinearMap.ext
    intro W
    simp only [add_apply,soundPrincipal_apply,acousticPrincipal,inner_add_right,
      acousticExchange_add_direction,smul_apply,id_apply,neg_add,add_smul,smul_add]
    abel
  map_smul' c b := by
    apply ContinuousLinearMap.ext
    intro U
    simp only [RingHom.id_apply,smul_apply,soundPrincipal_apply,acousticPrincipal,real_inner_smul_right,
      acousticExchange_smul_direction,smul_add,smul_smul,mul_neg]
    rw [mul_comm U.fst c]

/-- The actual fast principal coefficient, linear in the phase normal. -/
def soundFastDirection : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  -(soundPrincipalDirectionLinear.mkContinuous 2 soundPrincipal_norm_le)

theorem soundFastDirection_apply (b : Space) : soundFastDirection b = -soundPrincipal b := rfl

theorem norm_soundFastDirection_apply_le (b : Space) : ‖soundFastDirection b‖ ≤ 2 * ‖b‖ := by
  rw [soundFastDirection_apply,ContinuousLinearMap.opNorm_neg]
  exact soundPrincipal_norm_le b

/-- The velocity component as an operator on the sound fibre. -/
def soundVelocityProjection : AcousticFibre →L[ℝ] AcousticFibre :=
  energyPairMap.comp ((inr ℝ ℝ Space).comp (WithLp.sndL 2 ℝ ℝ Space))

theorem soundVelocityProjection_apply (W : AcousticFibre) :
    soundVelocityProjection W = energyPairMap (0,W.snd) := rfl

theorem norm_soundVelocityProjection_le : ‖soundVelocityProjection‖ ≤ 1 := by
  apply soundVelocityProjection.opNorm_le_bound zero_le_one
  intro W
  rw [soundVelocityProjection_apply,one_mul]
  have he : ‖energyPairMap (0,W.snd)‖ = ‖W.snd‖ := by
    change ‖WithLp.toLp 2 ((0:ℝ),W.snd)‖ = _
    rw [WithLp.prod_norm_eq_of_L2]
    simp
  rw [he]
  exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) W

private def soundModulationDirectionLinear :
    Space →ₗ[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre where
  toFun b := ((innerSL ℝ b).comp (WithLp.sndL 2 ℝ ℝ Space)).smulRight soundVelocityProjection
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro U
    simp only [smulRight_apply,comp_apply,WithLp.sndL_apply,innerSL_apply_apply,add_apply,
      inner_add_left,add_smul]
  map_smul' c b := by
    apply ContinuousLinearMap.ext
    intro U
    simp only [RingHom.id_apply,smulRight_apply,comp_apply,WithLp.sndL_apply,innerSL_apply_apply,
      smul_apply,real_inner_smul_left,smul_smul]

private theorem norm_soundModulationDirectionLinear_le (b : Space) :
    ‖soundModulationDirectionLinear b‖ ≤ 1 * ‖b‖ := by
  apply (soundModulationDirectionLinear b).opNorm_le_bound (by positivity)
  intro U
  change ‖⟪b,U.snd⟫ • soundVelocityProjection‖ ≤ (1 * ‖b‖) * ‖U‖
  rw [norm_smul,one_mul,Real.norm_eq_abs]
  calc
    _ ≤ |⟪b,U.snd⟫| * 1 := mul_le_mul_of_nonneg_left norm_soundVelocityProjection_le (abs_nonneg _)
    _ ≤ ‖b‖ * ‖U.snd‖ := by rw [mul_one]; exact abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) U) (norm_nonneg b)

/-- The actual first-profile modulation coefficient. It reads the left
velocity and applies only to the velocity part of the right profile. -/
def soundModulationDirection : Space →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
  soundModulationDirectionLinear.mkContinuous 1 norm_soundModulationDirectionLinear_le

theorem soundModulationDirection_apply (b : Space) (U W : AcousticFibre) :
    soundModulationDirection b U W = ⟪b,U.snd⟫ • energyPairMap (0,W.snd) := rfl

theorem norm_soundModulationDirection_apply_le (b : Space) : ‖soundModulationDirection b‖ ≤ 1 * ‖b‖ :=
  norm_soundModulationDirectionLinear_le b

theorem soundModulationDirection_fibre_eq (b : Space) (U W : SoundState) :
    soundModulationDirection b (soundFibreEquiv U) (soundFibreEquiv W) =
      soundFibreEquiv (⟪b,U.fst⟫ • W.fst,0) := by
  rw [soundModulationDirection_apply,soundFibreEquiv_apply,soundFibreEquiv_apply,soundFibreEquiv_apply]
  change ⟪b,U.fst⟫ • energyPairMap (0,W.fst) = _
  rw [← map_smul,Prod.smul_mk,smul_zero]

end ChaplyginBlowup.Acoustic
