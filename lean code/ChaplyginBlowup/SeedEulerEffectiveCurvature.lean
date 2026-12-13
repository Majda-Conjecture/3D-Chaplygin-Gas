import ChaplyginBlowup.SeedEulerMassResidual
import ChaplyginBlowup.SoundEnthalpyCalculus
import ChaplyginBlowup.JacobiPhysicalCoefficients
import ChaplyginBlowup.AcousticIntegralBalance

/-! On the exact Chaplygin seed, the terms involving the two Euler residuals in
`eq:round7-effective-curvature` vanish. Its effective coefficient is the spatial
Hessian of the same enthalpy appearing in Proposition 6.5. -/
noncomputable section
open Set ContinuousLinearMap
open scoped Topology ContDiff
namespace ChaplyginBlowup
open Acoustic Newtonian

private theorem SolvesOn.soundDifferentiableAt {u : Flow} {T t : ℝ} (sol : SolvesOn u T)
    (ht : t ∈ Ioo 0 T) (x : Space) :
    DifferentiableAt ℝ (Function.uncurry u.v) (t,x) ∧
      DifferentiableAt ℝ (fun z : SpaceTime => (u.ρ z.1 z.2)⁻¹) (t,x) := by
  have nb : Ico (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 (t,x) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t,x) ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) from ⟨ht,mem_univ x⟩))
      (prod_mono Ioo_subset_Ico_self Subset.rfl)
  exact ⟨(sol.smoothV.contDiffAt nb).differentiableAt (by simp),
    ((sol.smoothRho.contDiffAt nb).differentiableAt (by simp)).inv
      (sol.positiveRho t (Ioo_subset_Ico_self ht) x).ne'⟩

private theorem SolvesOn.enthalpy_gradient_slice {u : Flow} {T t : ℝ} (sol : SolvesOn u T)
    (ht : t ∈ Ioo 0 T) (x : Space) :
    spatialGradient (chaplyginEnthalpy (Function.uncurry u.ρ)) (t,x) =
      gradient (fun y => (1-((u.ρ t y)⁻¹)^2)/2) x := by
  have sound := (sol.soundDifferentiableAt ht x).2
  have h : DifferentiableAt ℝ (fun z : SpaceTime => (1-((u.ρ z.1 z.2)⁻¹)^2)/(2:ℝ)) (t,x) := by
    simp only [div_eq_mul_inv]
    exact ((differentiableAt_const (1:ℝ)).sub (sound.pow 2)).mul_const (2:ℝ)⁻¹
  exact spatialGradient_slice (u := chaplyginEnthalpy (Function.uncurry u.ρ)) h

theorem SolvesOn.momentum_residual_zero {u : Flow} {T t : ℝ} (sol : SolvesOn u T)
    (ht : t ∈ Ioo 0 T) (x : Space) :
    momentumResidual (Function.uncurry u.ρ) (Function.uncurry u.v) (t,x) = 0 := by
  let v := Function.uncurry u.v
  let c (z : SpaceTime) := (u.ρ z.1 z.2)⁻¹
  obtain ⟨dv,dc⟩ := sol.soundDifferentiableAt ht x
  have dt : derivWithin (fun s => u.v s x) (Ici 0) t = fderiv ℝ v (t,x) (1,0) :=
    (hasDerivAt_timeSlice dv).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht.1.le)
  have space := dv.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  have dx : fderiv ℝ (u.v t) x (u.v t x) = fderiv ℝ v (t,x) (0,u.v t x) :=
    congrArg (fun L : Space →L[ℝ] Space => L (u.v t x)) space.fderiv
  have law := ((solves_iff_sound_equations sol.positiveTime sol.smoothV sol.smoothRho
    sol.positiveRho).mp sol t (Ioo_subset_Ico_self ht) x).2
  rw [dt,dx] at law
  have mat : materialDerivative v v (t,x) = c (t,x) • gradient (fun y => c (t,y)) x := by
    change fderiv ℝ v (t,x) (1,u.v t x) = _
    rw [show ((1,u.v t x) : SpaceTime) = (1,0)+(0,u.v t x) by simp,map_add]
    exact law
  have dcx : DifferentiableAt ℝ (fun y => c (t,y)) x :=
    dc.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).differentiableAt
  rw [momentumResidual,sol.enthalpy_gradient_slice ht x,enthalpy_gradient_of_soundSpeed dcx,mat,
    neg_smul,add_neg_cancel]

theorem SolvesOn.effective_curvature_eq_enthalpy_hessian {u : Flow} {T t : ℝ} (sol : SolvesOn u T)
    (ht : t ∈ Ioo 0 T) (x : Space) :
    let ρ := Function.uncurry u.ρ
    let v := Function.uncurry u.v
    velocityJacobian (momentumResidual ρ v) (t,x) = 0 ∧
      effectiveJacobiCurvature ρ v (t,x) = fderiv ℝ (gradient (fun y => (1-((u.ρ t y)⁻¹)^2)/2)) x := by
  intro ρ v
  have zeroField : (fun y => momentumResidual ρ v (t,y)) = (fun _ => (0:Space)) :=
    funext (sol.momentum_residual_zero ht)
  have dz : velocityJacobian (momentumResidual ρ v) (t,x) = 0 := by
    change fderiv ℝ (fun y => momentumResidual ρ v (t,y)) x = 0
    rw [zeroField]
    simp
  have hH : velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x) =
      fderiv ℝ (gradient (fun y => (1-((u.ρ t y)⁻¹)^2)/2)) x :=
    congrArg (fun F : Space → Space => fderiv ℝ F x) (funext (sol.enthalpy_gradient_slice ht))
  have zeroMass : relativeMassResidual ρ v (t,x) = 0 := sol.relative_mass_residual_zero ht x
  refine ⟨dz,?_⟩
  rw [effectiveJacobiCurvature,zeroMass,dz,hH]
  simp only [zero_div, map_zero, add_zero]
  ext e
  simp

end ChaplyginBlowup
