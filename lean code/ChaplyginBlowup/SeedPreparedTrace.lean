import ChaplyginBlowup.SoundNewtonRemainder

/-! The actual PDE determines the time derivative of the prepared data.
The zero scalar derivative and the extra factor of μ follow from the same trace. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 3200000 in
theorem prepared_trace_time_derivative {v : SpaceTime → Space} {c : SpaceTime → ℝ}
    {b : Space → Space} {μ : ℝ}
    (hb : Differentiable ℝ b) (hSol : ∀ x, soundResidual v c (0,x) = 0)
    (hv₀ : ∀ x, v (0,x) = μ • b x) (hc₀ : ∀ x, c (0,x) = 1)
    (hDiv : ∀ x, divergence b x = 0)
    {x : Space} (hv : DifferentiableAt ℝ v (0,x)) (hc : DifferentiableAt ℝ c (0,x)) :
    fderiv ℝ v (0,x) (1,0) = -(μ^2) • (fderiv ℝ b x (b x)) ∧
      timePartial c (0,x) = 0 := by
  let z : SpaceTime := (0,x)
  have hv' : (fun y : Space => v (0,y)) = μ • b := funext hv₀
  have hc' : (fun y : Space => c (0,y)) = 1 := funext hc₀
  have hM : velocityJacobian v z = μ • fderiv ℝ b x := by
    change fderiv ℝ (fun y => v (0,y)) x = _
    rw [hv',fderiv_const_smul (hb x) μ]
  have hgrad : spatialGradient c z = 0 := by
    rw [spatialGradient_slice hc,hc']
    simp [gradient]
  have hDiv' : spatialDivergence v z = 0 := by
    unfold spatialDivergence divergence
    change (∑ i : Fin 3, velocityJacobian v z (axis i) i) = 0
    rw [hM]
    simp only [smul_apply,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum]
    change μ * divergence b x = 0
    rw [hDiv,mul_zero]
  have hvD : materialDerivative v v z = fderiv ℝ v z (1,0)+velocityJacobian v z (v z) := by
    unfold materialDerivative
    rw [show ((1,v z):SpaceTime) = (1,0)+(0,v z) by simp,map_add,velocityJacobian_apply hv]
    rfl
  have hcD : materialDerivative v c z = timePartial c z := by
    unfold materialDerivative timePartial
    rw [show ((1,v z):SpaceTime) = (1,0)+(0,v z) by simp,map_add]
    have h := spatialGradient_inner hc (v z)
    rw [hgrad,inner_zero_left] at h
    rw [← h,add_zero]
  have hm := congrArg Prod.fst (hSol x)
  have hρ := congrArg Prod.snd (hSol x)
  change materialDerivative v v z - c z • spatialGradient c z = (0:Space) at hm
  change materialDerivative v c z - c z*spatialDivergence v z = (0:ℝ) at hρ
  rw [hvD,hgrad,smul_zero,sub_zero,hM,hv₀ x,smul_apply,map_smul,smul_smul,← pow_two] at hm
  rw [hcD,hDiv',mul_zero,sub_zero] at hρ
  refine ⟨?_,hρ⟩
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hm

end ChaplyginBlowup.Seed
