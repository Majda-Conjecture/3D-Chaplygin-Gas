import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow
import ChaplyginBlowup.OuterSeedFirstTarget
import ChaplyginBlowup.FirstRayParentGradientAtTarget
import ChaplyginBlowup.RayPhysicalNextFrame

/-! The first physical target, its actual parent gradient and the two
transported directions that determine the child frame. -/

noncomputable section
open Set InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4000000 in
theorem FirstOuterRayPhysicalFlow.first_target_frame_on_exact_parent
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v))
    (hμ : 0 < μ) (hz : 0 < z) (seed : old.IsManuscriptSeed)
    (target : ray.data.targetTime = outerSlowWidth z 0)
    (theta : ray.data.Θ ≤ 4*(z^4)^2) :
    let D := ray.data
    let t := D.targetTime/μ
    let M := D.M D.center D.targetTime
    let p := unit (D.r D.center D.targetTime)
    let q := unit (D.w D.center D.targetTime)
    t = old.target+(outerFrameScale z 1/Real.sqrt (old.tilt*old.coupling*outerShearSize z 0))/μ ∧
    M = μ⁻¹ • fderiv ℝ (old.flow.v t) 0 ∧ ‖M‖ ≤ 96*outerShearSize z 0 ∧
    ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ⟪p,q⟫_ℝ = 0 ∧
    frameMatrix M p q 0 1 = D.nextCoupling ∧ frameMatrix M p q 2 1/D.nextCoupling = D.nextTilt := by
  intro D t M p q
  have targetOnWindow : D.targetTime ∈ Icc (0:ℝ) S := by
    simpa only [ray.window] using ray.data.target_time_mem
  let slice : Icc (0:ℝ) (S/μ) := ⟨t,div_nonneg targetOnWindow.1 hμ.le,
    div_le_div_of_nonneg_right targetOnWindow.2 hμ.le⟩
  have slow : μ*(slice:ℝ) = D.targetTime := by
    change μ*(D.targetTime/μ) = D.targetTime
    field_simp [hμ.ne']
  have actual := ray.gradient slice D.center
  rw [ray.center,ray.center_fixed slice,slow] at actual
  have matrix : M = μ⁻¹ • fderiv ℝ (old.flow.v t) 0 := by
    calc
      M = μ⁻¹ • (μ • M) := by rw [smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
      _ = _ := congrArg (fun A : Space →L[ℝ] Space => μ⁻¹ • A) actual.symm
  have cap : ‖M‖ ≤ 96*outerShearSize z 0 := physicalGeometry_first_parent_gradient_le_on_horizon
    D (pow_pos hz 4) theta ray.start target D.center ⟨D.target_pos.le,D.target_le_horizon⟩
  obtain ⟨F,F₁,Z,Z₁,geometry⟩ := ray.geometry
  obtain ⟨_,oriented,_⟩ := Ray.PhysicalGeometryConclusion.next_frame_on_targetInterval geometry ray.height_pos
  have endTime : D.targetTime ≤ D.time D.H := targetOnWindow.2.trans_eq ray.horizon.symm
  obtain ⟨hp,hq,hpq,_⟩ := oriented D.targetTime ⟨le_rfl,endTime⟩
  exact ⟨(congrArg (fun s : ℝ => s/μ) target).trans (seed.first_target_clock hz).symm,
    matrix,cap,hp,hq,hpq,rfl,rfl⟩

end ChaplyginBlowup.Seed
