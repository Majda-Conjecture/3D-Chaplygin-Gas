import ChaplyginBlowup.ExactParentCurvatureBounds
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! The two different curvature constants on the exact parent give
the same constants for the ambient representative used by the
linear inverse. The slice Hessian agrees also at the time faces. -/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

set_option maxHeartbeats 9500000 in
theorem SolvesOn.curvature_bounds_on_ambient_packet {u : Flow} {T U C₀ C₁ : ℝ}
    (sol : SolvesOn u T) (hUT : U ≤ T)
    (bound : ∀ (t : Icc (0:ℝ) T) x,
      let H := fderiv ℝ (gradient (fun y => (1-((u.ρ t y)⁻¹)^2)/2)) x
      ‖H‖ ≤ C₀ ∧ ∀ q : Space, ⟪H q,q⟫_ℝ ≤ C₁*‖q‖^2)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : EqOn c (fun z => (u.ρ z.1 z.2)⁻¹) (Icc 0 U ×ˢ (univ : Set Space)))
    (hv : EqOn v (Function.uncurry u.v) (Icc 0 U ×ˢ (univ : Set Space))) :
    let ρ (z : SpaceTime) := (c z)⁻¹
    let e := chaplyginEnthalpy ρ
    let grad (z : SpaceTime) := gradient (fun x => e (z.1,x)) z.2
    (∀ᵐ z ∂slabVolume U, ‖jacobiCurvature ρ v z‖ ≤ C₀) ∧
    (∀ᵐ z ∂slabVolume U, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫_ℝ ≤ C₁*‖q‖^2) ∧
    ∀ (t : Icc (0:ℝ) U) x,
      ‖velocityJacobian grad (t,x)‖ ≤ C₀ ∧ ∀ q : Space, ⟪velocityJacobian grad (t,x) q,q⟫_ℝ ≤ C₁*‖q‖^2 := by
  intro ρ e grad
  obtain ⟨hJac,hEff⟩ := sol.curvature_bounds_on_packet_window hUT bound
  have hSame := physical_coefficients_eqOn_of_closed_background hc hv
  have hJacEq : EqOn (jacobiCurvature ρ v) (jacobiCurvature (Function.uncurry u.ρ) (Function.uncurry u.v))
      (Ioo 0 U ×ˢ (univ : Set Space)) := by
    simpa only [inv_inv,Function.uncurry_def] using hSame.2.2.2.2.2.1
  have hEffEq : EqOn (effectiveJacobiCurvature ρ v)
      (effectiveJacobiCurvature (Function.uncurry u.ρ) (Function.uncurry u.v))
      (Ioo 0 U ×ˢ (univ : Set Space)) := by
    simpa only [inv_inv,Function.uncurry_def] using hSame.2.2.2.2.2.2
  have points : ∀ᵐ z ∂slabVolume U, z ∈ Ioo (0:ℝ) U ×ˢ (univ : Set Space) :=
    ae_slab_of_forall_interior fun _ hz => hz
  refine ⟨?_,?_,?_⟩
  · filter_upwards [points,hJac] with z h hz
    rwa [hJacEq h]
  · filter_upwards [points,hEff] with z h hz
    rwa [hEffEq h]
  · intro t x
    have he : (fun y => e (t,y)) = fun y => (1-((u.ρ t y)⁻¹)^2)/2 := by
      funext y
      simp only [e,ρ,chaplyginEnthalpy,inv_inv,
        hc (show ((t:ℝ),y) ∈ Icc 0 U ×ˢ (univ : Set Space) from ⟨t.property,mem_univ _⟩)]
    change ‖fderiv ℝ (gradient (fun y => e (t,y))) x‖ ≤ C₀ ∧
      ∀ q : Space, ⟪fderiv ℝ (gradient (fun y => e (t,y))) x q,q⟫_ℝ ≤ C₁*‖q‖^2
    rw [he]
    exact bound ⟨t,Icc_subset_Icc_right hUT t.property⟩ x

end ChaplyginBlowup
