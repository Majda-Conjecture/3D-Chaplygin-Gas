import ChaplyginBlowup.FirstPacketExactPhysicalCurvature
import ChaplyginBlowup.ProfileTimeSpaceCommutation
import ChaplyginBlowup.JacobiFiniteMaterialCoefficientFormulas

/-! Spatial Hessian of the actual slow pressure up to both faces of the
packet's own time cylinder. -/

noncomputable section
open Set InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- The slow pressure Hessian at a physical position and slow time. -/
def slowPressureSpatialHessian (μ : ℝ) (f : Flow) (w : SpaceTime) : Space →L[ℝ] Space :=
  fderiv ℝ (gradient (fun y : Space => (1-((f.ρ (w.1/μ) y)⁻¹)^2)/(2*μ^2))) w.2

theorem ExactPhysicalPacketCurvature.slow_hessian_regular
    {μ T S absolute budget : ℝ} {f : Flow} (physical : ExactPhysicalPacketCurvature T absolute budget f)
    (hμ : 0 < μ) (hS : 0 < S) (window : S/μ ≤ T) :
    let slab := Icc (0:ℝ) S ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ (slowPressureSpatialHessian μ f) slab ∧
      ∀ w ∈ slab, (slowPressureSpatialHessian μ f w).adjoint = slowPressureSpatialHessian μ f w := by
  intro slab
  obtain ⟨c,_v,_upper,hc,_hv,cs,_vs,field,_equations⟩ := physical
  let p (w : SpaceTime) := (1-(c (w.1/μ,w.2))^2)/(2*μ^2)
  let g (w : SpaceTime) := gradient (fun y : Space => p (w.1,y)) w.2
  have rescale : ContDiff ℝ ∞ (fun w : SpaceTime => (w.1/μ,w.2)) :=
    (contDiff_fst.div_const μ).prodMk contDiff_snd
  have slice (t : ℝ) (ht : t ∈ Icc 0 S) : t/μ ∈ Icc 0 T :=
    ⟨div_nonneg ht.1 hμ.le,(div_le_div_of_nonneg_right ht.2 hμ.le).trans window⟩
  have cs' := cs.comp rescale.contDiffOn (s := slab) (fun w hw => ⟨slice w.1 hw.1,mem_univ w.2⟩)
  have ps : ContDiffOn ℝ ∞ p slab := (contDiffOn_const.sub (cs'.pow 2)).div_const _
  have pc : ContDiff ℝ 2 p := (contDiff_const.sub ((hc.comp ((contDiff_fst.div_const μ).prodMk contDiff_snd)).pow 2)).div_const _
  have gs : ContDiffOn ℝ ∞ g slab :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (profile_timeJet_spatialSliceDerivative hS isOpen_univ ps 0).1
  have jac : ContDiffOn ℝ ∞ (velocityJacobian g) slab :=
    (profile_timeJet_spatialSliceDerivative hS isOpen_univ gs 0).1
  have same : EqOn (slowPressureSpatialHessian μ f) (velocityJacobian g) slab := by
    intro w hw
    have sliceEq : (fun y : Space => (1-((f.ρ (w.1/μ) y)⁻¹)^2)/(2*μ^2)) = fun y => p (w.1,y) := by
      funext y
      dsimp only [p]
      rw [(field ⟨w.1/μ,slice w.1 hw.1⟩ y).1]
    exact congrArg (fun h : Space → ℝ => fderiv ℝ (gradient h) w.2) sliceEq
  refine ⟨jac.congr same,?_⟩
  have joint : spatialGradient p = g := funext fun w =>
    spatialGradient_slice ((pc.differentiable (by norm_num)).differentiableAt)
  intro w hw
  rw [same hw,← joint]
  exact spatialHessian_adjoint_eq_of_contDiffTwo isOpen_univ pc.contDiffOn (mem_univ w)

end ChaplyginBlowup.Seed
