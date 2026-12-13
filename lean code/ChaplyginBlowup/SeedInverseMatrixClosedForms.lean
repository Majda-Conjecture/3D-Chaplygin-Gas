import ChaplyginBlowup.SeedClosedJacobianRates
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Put the manuscript's two inverse-matrix time equations in a form
where the weighted factor is a forward deformation or one of its
two time derivatives. The matrices are evaluated at the same label. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 5500000 in
theorem closed_inverse_deformation_forms {T : ℝ} {X v : SpaceTime → Space}
    (hT : 0 < T) (flow : ClosedSlabFlowRegularity T X v) :
    let I := Icc (0:ℝ) T
    let F := velocityJacobian X
    let G := inverseFlowJacobian X
    ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) →
    ∀ (t : I) (x : Space),
      let f (s : ℝ) := F (s,x)-1
      let g (s : ℝ) := G (s,x)-1
      let f₁ := derivWithin f I (t:ℝ)
      let f₂ := derivWithin (derivWithin f I) I (t:ℝ)
      let g₀ := G (t,x)
      g t = -(g₀*f t) ∧
      derivWithin g I (t:ℝ) = -(g₀*(f₁*g₀)) ∧
      derivWithin (derivWithin g I) I (t:ℝ) =
        (2:ℝ) • (g₀*((f₁*g₀)*(f₁*g₀)))-g₀*(f₂*g₀) := by
  intro I F G smooth t x f g f₁ f₂ g₀
  let S := I ×ˢ (univ : Set Space)
  let z : SpaceTime := (t,x)
  let Dv := velocityJacobian v
  let A := Dv (flowLift X z)
  let q := flowLift X z
  let A₁ := fderivWithin ℝ Dv S q (1,0)+fderiv ℝ (fun y => Dv (q.1,y)) q.2 (v q)
  obtain ⟨_,hf,hg,hff,hgg⟩ := closed_flow_jacobian_time_rates hT flow smooth t x
  have Fg : F z*g₀ = 1 := Ring.mul_inverse_cancel _ (flow.jacobian_isUnit t x)
  have gF : g₀*F z = 1 := Ring.inverse_mul_cancel _ (flow.jacobian_isUnit t x)
  have unique := uniqueDiffOn_Icc hT t t.property
  have fp : f₁ = A*F z := by
    dsimp only [f₁,f]
    rw [derivWithin_sub_const]
    exact hf.derivWithin unique
  have fpp : f₂ = (A₁+A*A)*F z := by
    dsimp only [f₂,f]
    rw [derivWithin_sub_const_fun]
    exact hff.derivWithin unique
  have gp : derivWithin g I (t:ℝ) = -(g₀*A) := by
    dsimp only [g]
    rw [derivWithin_sub_const]
    exact hg.derivWithin unique
  have gpp : derivWithin (derivWithin g I) I (t:ℝ) = g₀*(A*A-A₁) := by
    dsimp only [g]
    rw [derivWithin_sub_const_fun]
    exact hgg.derivWithin unique
  have fpG : f₁*g₀ = A := by rw [fp,mul_assoc,Fg,mul_one]
  have fppG : f₂*g₀ = A₁+A*A := by rw [fpp,mul_assoc,Fg,mul_one]
  refine ⟨?_,by rw [gp,fpG],?_⟩
  · change g₀-1 = -(g₀*(F z-1))
    apply ContinuousLinearMap.ext
    intro w
    have fixed := congrArg (fun Q : Space →L[ℝ] Space => Q w) gF
    simp only [mul_apply_eq_comp,one_apply_eq_self] at fixed
    simp only [sub_apply,neg_apply,mul_apply_eq_comp,one_apply_eq_self,map_sub,fixed,neg_sub]
  · rw [gpp,fpG,fppG]
    apply ContinuousLinearMap.ext
    intro w
    simp only [mul_apply_eq_comp,sub_apply,smul_apply,add_apply,map_sub,map_add,two_smul]
    abel

end ChaplyginBlowup.Seed
