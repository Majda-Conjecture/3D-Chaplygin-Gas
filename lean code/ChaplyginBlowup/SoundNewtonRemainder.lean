import ChaplyginBlowup.AcousticCoupledStrong
import Mathlib.Tactic.Module

/-! The exact quadratic residual of the original sound-speed equations. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def soundResidual (v : SpaceTime → Space) (c : SpaceTime → ℝ) (z : SpaceTime) : Space × ℝ :=
  (materialDerivative v v z - c z • spatialGradient c z,
    materialDerivative v c z - c z * spatialDivergence v z)

def soundLinearization (v : SpaceTime → Space) (c : SpaceTime → ℝ)
    (w : SpaceTime → Space) (σ : SpaceTime → ℝ) (z : SpaceTime) : Space × ℝ :=
  (materialDerivative v w z + velocityJacobian v z (w z) -
    spatialGradient (fun y => c y * σ y) z,
    materialDerivative v σ z + fderiv ℝ c z (0,w z) -
      c z * spatialDivergence w z - σ z * spatialDivergence v z)

def soundQuadraticResidual (w : SpaceTime → Space) (σ : SpaceTime → ℝ)
    (z : SpaceTime) : Space × ℝ :=
  (velocityJacobian w z (w z) - σ z • spatialGradient σ z,
    fderiv ℝ σ z (0,w z) - σ z * spatialDivergence w z)

private theorem materialDerivative_add_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f h : SpaceTime → E} (v w : SpaceTime → Space) {z : SpaceTime}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    materialDerivative (fun y => v y+w y) (fun y => f y+h y) z =
      materialDerivative v f z + materialDerivative v h z +
        fderiv ℝ f z (0,w z) + fderiv ℝ h z (0,w z) := by
  unfold materialDerivative
  rw [fderiv_fun_add hf hh]
  change (fderiv ℝ f z + fderiv ℝ h z) (1,v z+w z) = _
  rw [show ((1,v z+w z) : SpaceTime) = (1,v z)+(0,w z) by simp]
  simp only [add_apply,map_add]
  abel

private theorem spatialGradient_add_and_mul {c σ : SpaceTime → ℝ} {z : SpaceTime}
    (hc : DifferentiableAt ℝ c z) (hσ : DifferentiableAt ℝ σ z) :
    spatialGradient (fun y => c y+σ y) z = spatialGradient c z + spatialGradient σ z ∧
    spatialGradient (fun y => c y*σ y) z = σ z • spatialGradient c z + c z • spatialGradient σ z := by
  constructor
  · apply ext_inner_right ℝ
    intro e
    change ⟪spatialGradient (c+σ) z,e⟫ = _
    rw [inner_add_left,spatialGradient_inner (hc.add hσ),spatialGradient_inner hc,
      spatialGradient_inner hσ,fderiv_add hc hσ,add_apply]
  · apply ext_inner_right ℝ
    intro e
    change ⟪spatialGradient (c*σ) z,e⟫ = _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
      spatialGradient_inner (hc.mul hσ),spatialGradient_inner hc,spatialGradient_inner hσ]
    rw [fderiv_mul hc hσ]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring

set_option maxHeartbeats 3300000 in
theorem soundResidual_add_eq {v w : SpaceTime → Space} {c σ : SpaceTime → ℝ} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hc : DifferentiableAt ℝ c z) (hσ : DifferentiableAt ℝ σ z) :
    soundResidual (fun y => v y+w y) (fun y => c y+σ y) z =
      soundResidual v c z + soundLinearization v c w σ z + soundQuadraticResidual w σ z := by
  obtain ⟨hAdd,hMul⟩ := spatialGradient_add_and_mul hc hσ
  have hDiv := spatialDivergence_add hv hw
  apply Prod.ext
  · change materialDerivative (fun y => v y+w y) (fun y => v y+w y) z -
      (c z+σ z) • spatialGradient (fun y => c y+σ y) z = _
    simp only [soundResidual,soundLinearization,soundQuadraticResidual,Prod.fst_add]
    rw [materialDerivative_add_shift v w hv hw,hAdd,hMul,
      velocityJacobian_apply hv,velocityJacobian_apply hw]
    simp only [directional]
    module
  · change materialDerivative (fun y => v y+w y) (fun y => c y+σ y) z -
      (c z+σ z)*spatialDivergence (fun y => v y+w y) z = _
    simp only [soundResidual,soundLinearization,soundQuadraticResidual,Prod.snd_add]
    rw [materialDerivative_add_shift v w hc hσ,hDiv]
    ring

/-- If the linear solve cancels the current residual, the remaining
residual is exactly quadratic in that same correction. -/
theorem soundResidual_of_exact_linear_correction
    {v w : SpaceTime → Space} {c σ : SpaceTime → ℝ} {z : SpaceTime}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z)
    (hc : DifferentiableAt ℝ c z) (hσ : DifferentiableAt ℝ σ z)
    (hLin : soundLinearization v c w σ z = -soundResidual v c z) :
    soundResidual (fun y => v y+w y) (fun y => c y+σ y) z =
      soundQuadraticResidual w σ z := by
  rw [soundResidual_add_eq hv hw hc hσ,hLin,add_neg_cancel,zero_add]

end ChaplyginBlowup.Acoustic
