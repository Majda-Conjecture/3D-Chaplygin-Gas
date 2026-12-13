import ChaplyginBlowup.WeightedSoundVelocityFirstDerivative
import ChaplyginBlowup.ManuscriptNewtonTrialCurvatureCaps
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The material curvature uses a mixed time-space derivative and a
pure spatial second derivative of the same velocity correction. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 12500000 in
theorem weightedSoundVelocity_fderiv_jacobian_le
    {F : SpaceTime → AcousticFibre} (hF : ContDiff ℝ 2 F) (t : ℝ) (x : Space)
    {a R M : ℝ} (hM : 0 ≤ M) (hSlice : ContDiff ℝ ∞ (fun y => F (t,y))) :
    let χ := conjugatingWeight a R x
    let A (y : Space) := directional (1,0) F (t,y)
    let v (z : SpaceTime) := (F z).snd
    χ*‖A x‖ ≤ M →
    (∀ i : Fin 3, χ*‖directional (axis i) A x‖ ≤ M) →
    (∀ w : Fin 2 → Fin 3, χ*‖orderedDerivative ((List.ofFn w).map axis) (fun y => F (t,y)) x‖ ≤ M) →
    χ*‖fderiv ℝ (velocityJacobian v) (t,x)‖ ≤ 12*M := by
  intro χ A v h₀ h₁ h₂
  have hχ : 0 < χ := conjugatingWeight_pos a R x
  let S := WithLp.sndL 2 ℝ ℝ Space
  have hv : ContDiff ℝ 2 v := S.contDiff.comp hF
  have hAcd : ContDiff ℝ 1 (directional (1,0) F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hAd : DifferentiableAt ℝ A x :=
    (hAcd.differentiable (by simp) (t,x)).comp x (hasFDerivAt_prodMk_right t x).differentiableAt
  have hTime : directional (1,0) v = (fun z => S (directional (1,0) F z)) := by
    funext z
    exact directional_map S (1,0) (hF.differentiable (by norm_num) z)
  have hMixed : χ*‖velocityJacobian (directional (1,0) v) (t,x)‖ ≤ 3*M := by
    rw [hTime]
    exact (weightedSoundVelocity_norm_and_fderiv_le hM hAd h₀ h₁).2
  have hS : ‖S‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro p
    rw [one_mul]
    exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) p
  let G (y : Space) := F (t,y)
  let V (y : Space) := v (t,y)
  have hV : ContDiff ℝ ∞ V := S.contDiff.comp hSlice
  have hWord (w : Fin 2 → Fin 3) :
      χ*‖orderedDerivative ((List.ofFn w).map axis) V x‖ ≤ M := by
    rw [show V = S ∘ G from rfl,
      orderedDerivative_map isOpen_univ _ S hSlice.contDiffOn (mem_univ x)]
    calc
      _ ≤ χ*(‖S‖*‖orderedDerivative ((List.ofFn w).map axis) G x‖) :=
        mul_le_mul_of_nonneg_left (S.le_opNorm _) hχ.le
      _ ≤ χ*(1*‖orderedDerivative ((List.ofFn w).map axis) G x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS (norm_nonneg _)) hχ.le
      _ ≤ _ := by simpa only [one_mul, G] using h₂ w
  have hSpatial : χ*‖iteratedFDeriv ℝ 2 V x‖ ≤ 9*M := by
    calc
      _ ≤ χ*(∑ w : Fin 2 → Fin 3, ‖orderedDerivative ((List.ofFn w).map axis) V x‖) :=
        mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_coordinateWord 2 hV x) hχ.le
      _ = ∑ w : Fin 2 → Fin 3, χ*‖orderedDerivative ((List.ofFn w).map axis) V x‖ := by
        rw [Finset.mul_sum]
      _ ≤ ∑ _w : Fin 2 → Fin 3, M := Finset.sum_le_sum fun w _ => hWord w
      _ = _ := by simp
  calc
    _ ≤ χ*(‖velocityJacobian (directional (1,0) v) (t,x)‖+‖iteratedFDeriv ℝ 2 V x‖) :=
      mul_le_mul_of_nonneg_left (norm_fderiv_velocityJacobian_le_spatial_and_mixed hv t x) hχ.le
    _ ≤ 3*M+9*M := by rw [mul_add]; exact add_le_add hMixed hSpatial
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
