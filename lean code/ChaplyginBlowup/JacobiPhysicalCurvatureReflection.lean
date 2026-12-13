import ChaplyginBlowup.SoundReflection
import ChaplyginBlowup.JacobiFiniteTimeMomentumIdentity

/-! The curvature and relative mass coefficient have the original parity
on the open physical slab, using the actual two derivatives of the background. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

private theorem materialDerivative_reflection_of_even {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : SpaceTime → E} {v : SpaceTime → Space} {z : SpaceTime} (hz : z ∈ O)
    (hA : DifferentiableAt ℝ A z) (hEven : ∀ w ∈ O, A (soundSpaceReflect w) = A w)
    (hv : v (soundSpaceReflect z) = -v z) :
    materialDerivative v A (soundSpaceReflect z) = materialDerivative v A z := by
  have hAR : HasFDerivAt A (fderiv ℝ A z) (soundSpaceReflect (soundSpaceReflect z)) := by
    simp only [soundSpaceReflect_apply,neg_neg]
    exact hA.hasFDerivAt
  have hEq : A =ᶠ[𝓝 (soundSpaceReflect z)] fun w => A (soundSpaceReflect w) := by
    filter_upwards [hO.mem_nhds (hR hz)] with w hw
    exact (hEven w hw).symm
  have hD := ((hAR.comp (soundSpaceReflect z) soundSpaceReflect.hasFDerivAt).congr_of_eventuallyEq hEq).fderiv
  unfold materialDerivative
  rw [hD,comp_apply,hv,soundSpaceReflect_apply,neg_neg]

set_option maxHeartbeats 4500000 in
theorem jacobiCurvature_reflection_of_contDiffTwo {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v O) (hρ : ContDiffOn ℝ 2 ρ O) (hρ₀ : ∀ y ∈ O, ρ y ≠ 0)
    (hV : ∀ z ∈ O, v (soundSpaceReflect z) = -v z)
    (hρEven : ∀ z ∈ O, ρ (soundSpaceReflect z) = ρ z)
    {z : SpaceTime} (hz : z ∈ O) :
    jacobiCurvature ρ v (soundSpaceReflect z) = jacobiCurvature ρ v z := by
  have hCoeff (y : SpaceTime) (hy : y ∈ O) := soundBackgroundReflection_materialCoefficients hO hR
    (fun w hw => (hv.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num))
    (fun w hw => (hρ.contDiffAt (hO.mem_nhds hw)).differentiableAt (by norm_num))
    hV hρEven hy
  have hEven (y : SpaceTime) (hy : y ∈ O) :
      velocityJacobian v (soundSpaceReflect y) = velocityJacobian v y := (hCoeff y hy).1
  have hJ := hEven z hz
  have hD : spatialDivergence v (soundSpaceReflect z) = spatialDivergence v z := by
    change (∑ i : Fin 3, velocityJacobian v (soundSpaceReflect z) (axis i) i) =
      ∑ i : Fin 3, velocityJacobian v z (axis i) i
    rw [hJ]
  have hγ : relativeMassResidual ρ v (soundSpaceReflect z) = relativeMassResidual ρ v z := by
    unfold relativeMassResidual
    rw [(hCoeff z hz).2.1,hD,hρEven z hz]
  have hA : DifferentiableAt ℝ (velocityJacobian v) z :=
    ((velocityJacobian_contDiffOn_one_of_two hO hv).contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
  have hMat := materialDerivative_reflection_of_even hO hR hz hA hEven (hV z hz)
  rw [jacobiCurvature_eq_materialDerivative_of_contDiffTwo hO hv hρ hρ₀ (hR hz),
    jacobiCurvature_eq_materialDerivative_of_contDiffTwo hO hv hρ hρ₀ hz,hγ,hJ,hMat]

end ChaplyginBlowup.Acoustic
