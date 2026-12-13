import ChaplyginBlowup.ScaledSoundSymmetricQuadraticSource
import ChaplyginBlowup.WeightedSoundQuadraticProducts

/-! A zero residual of the exact weighted polynomial is the original
nonlinear sound time equation for the same unweighted field. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Newtonian

set_option maxHeartbeats 12500000 in
theorem soundPhysicalRate_of_weightedPerturbationResidual (a R : ℝ)
    (U V : Space → AcousticFibre) (hU : ContDiff ℝ ∞ U)
    (hEquation : ∀ x, V x-(∑ i : Fin 3, soundPrincipal (axis i) soundRest
          (directional (axis i) U x-(conjugatingLogGradient a R x i) • U x))+
        weightedSoundBilinearValue a R U U x = 0) :
    let u (x : Space) := (conjugatingWeight a R x)⁻¹ • U x
    ∀ x, (conjugatingWeight a R x)⁻¹ • V x =
      ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u x) (directional (axis i) u x) := by
  intro u x
  let χ := conjugatingWeight a R
  let g := conjugatingLogGradient a R
  let D (i : Fin 3) := directional (axis i) U x-(g x i) • U x
  have hχ : ContDiff ℝ ∞ χ := conjugatingWeight_contDiff a R
  have hPos (y : Space) : 0 < χ y := conjugatingWeight_pos a R y
  have hu : ContDiff ℝ ∞ u := (hχ.inv (fun y => (hPos y).ne')).smul hU
  have hMultiply (y : Space) : χ y • u y = U y := by
    change χ y • ((χ y)⁻¹ • U y) = U y
    rw [smul_smul,mul_inv_cancel₀ (hPos y).ne',one_smul]
  have hD (i : Fin 3) : χ x • directional (axis i) u x = D i := by
    have hDeriv : fderiv ℝ χ x (axis i) = χ x*(g x i) := by
      simpa only [χ,g,inner_axis] using conjugatingWeight_fderiv_apply a R x (axis i)
    have hEq : directional (axis i) U x =
        χ x • directional (axis i) u x+(g x i) • U x := by
      rw [show U = fun y => χ y • u y from funext fun y => (hMultiply y).symm,
        directional,fderiv_fun_smul (hχ.differentiable (by simp) x) (hu.differentiable (by simp) x),
        add_apply,smul_apply,smulRight_apply,hDeriv]
      change χ x • directional (axis i) u x+(χ x*(g x i)) • u x = (χ x • _)+(g x i) • (χ x • u x)
      rw [mul_comm (χ x),mul_smul]
    change _ = directional (axis i) U x-(g x i) • U x
    rw [hEq,add_sub_cancel_right]
  let A (i : Fin 3) := soundPrincipal (axis i)
  have hRhs : χ x • (∑ i : Fin 3, A i (soundRest+u x) (directional (axis i) u x)) =
      ∑ i : Fin 3, (A i soundRest (D i)+(χ x)⁻¹ • A i (U x) (D i)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul,hD,map_add,add_apply]
    change _+A i ((χ x)⁻¹ • U x) (D i) = _
    rw [map_smul,smul_apply]
  have hV := hEquation x
  change V x-(∑ i : Fin 3, A i soundRest (D i))+
    -(∑ i : Fin 3, (χ x)⁻¹ • A i (U x) (D i)) = 0 at hV
  rw [← Finset.smul_sum] at hV
  have hVEq : V x = χ x • (∑ i : Fin 3, A i (soundRest+u x) (directional (axis i) u x)) := by
    rw [hRhs,Finset.sum_add_distrib,← Finset.smul_sum]
    rw [← sub_eq_zero]
    convert hV using 1
    abel
  rw [hVEq,smul_smul,inv_mul_cancel₀ (hPos x).ne',one_smul]

end ChaplyginBlowup.Acoustic
