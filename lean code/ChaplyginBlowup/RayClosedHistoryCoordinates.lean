import ChaplyginBlowup.ClosedSlabFlowRates
import ChaplyginBlowup.ClosedIntervalDerivExtension
import ChaplyginBlowup.RayParticleTerminalCoordinate
import ChaplyginBlowup.AcousticTimeTestGraph

/-! The physical history has H¹ coordinates in its fixed transverse frame
using only one-sided deformation rates on the actual closed interval. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem history_fixedCarrier_coordinates_of_closed_flow_rates
    {X v : SpaceTime → Space} {T : ℝ} (hT : 0 < T) {a m₀ : Space}
    (hUnit : ∀ t ∈ Icc 0 T, IsUnit (velocityJacobian X (t,a)))
    (hF : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => velocityJacobian X (s,a))
      (velocityJacobian v (flowLift X (t,a))*velocityJacobian X (t,a)) (Icc 0 T) t)
    (Q : E →ₗᵢ[ℝ] Space)
    (hOnto : ∀ z : Space, ⟪m₀,z⟫ = 0 → ∃ y : E, Q y = z)
    {η u : ℝ → Space} (hη₀ : η 0 = 0) (ξT : E)
    (hηT : η T = velocityJacobian X (T,a) (Q ξT))
    (hη : ∀ t ∈ Icc 0 T, HasDerivAt η
      (velocityJacobian v (flowLift X (t,a)) (η t)+u t) t)
    (huc : ContinuousOn u (Icc 0 T))
    (hTang : ∀ t ∈ Icc 0 T,
      ⟪transportedPhaseCovector X m₀ (t,a),η t⟫ = 0 ∧
      ⟪transportedPhaseCovector X m₀ (t,a),u t⟫ = 0) :
    let F (t : ℝ) := velocityJacobian X (t,a)
    let R (t : ℝ) := Q.toContinuousLinearMap.adjoint.comp (inverseFlowJacobian X (t,a))
    ∃ z : H1 (E := E) T,
      trace hT z (leftEndpoint hT.le) = 0 ∧ trace hT z (rightEndpoint hT.le) = ξT ∧
      (∀ t : Icc (0:ℝ) T, trace hT z t = R t (η t)) ∧
      (((z : Graph T E).snd : ℝ → E) =ᵐ[timeMeasure T] fun t => R t (u t)) ∧
      (∀ t : Icc (0:ℝ) T, F t (Q (trace hT z t)) = η t) ∧
      (∀ᵐ t ∂timeMeasure T, F t (Q ((z : Graph T E).snd t)) = u t) := by
  intro F R
  have hLeft (t : ℝ) (ht : t ∈ Icc 0 T) (x : E) : R t (F t (Q x)) = x := by
    have he := congrArg (fun B : Space →L[ℝ] Space => B (Q x)) (Ring.inverse_mul_cancel _ (hUnit t ht))
    change inverseFlowJacobian X (t,a) (F t (Q x)) = Q x at he
    change Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (t,a) (F t (Q x))) = x
    rw [he]
    exact congrArg (fun B : E →L[ℝ] E => B x) Q.adjoint_comp_self
  have hRight (t : ℝ) (ht : t ∈ Icc 0 T) (w : Space)
      (hw : ⟪transportedPhaseCovector X m₀ (t,a),w⟫ = 0) : F t (Q (R t w)) = w := by
    have hPlane : ⟪m₀,inverseFlowJacobian X (t,a) w⟫ = 0 := by
      simpa only [transportedPhaseCovector,adjoint_inner_left] using hw
    obtain ⟨x,hx⟩ := hOnto _ hPlane
    have he := congrArg (fun B : Space →L[ℝ] Space => B w) (Ring.mul_inverse_cancel _ (hUnit t ht))
    change F t (inverseFlowJacobian X (t,a) w) = w at he
    have hx' : F t (Q x) = w := by rw [hx]; exact he
    rw [← hx',hLeft t ht x]
  let M (t : ℝ) := velocityJacobian v (flowLift X (t,a))
  have hRderiv (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt R (-(R t).comp (M t)) (Icc 0 T) t := by
    have hi := inverseFlowJacobian_hasDerivWithinAt_of_jacobian (hF t ht) (hUnit t ht)
    simpa only [R,M,mul_def,zero_comp,zero_add,comp_neg,comp_assoc] using
      (hasDerivWithinAt_const t (Icc 0 T) Q.toContinuousLinearMap.adjoint).clm_comp hi
  let ξ (t : ℝ) := R t (η t)
  let dξ (t : ℝ) := R t (u t)
  have rate (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt ξ (dξ t) (Icc 0 T) t := by
    apply ((hRderiv t ht).clm_apply (hη t ht).hasDerivWithinAt).congr_deriv
    change -(R t (M t (η t)))+R t (M t (η t)+u t) = R t (u t)
    rw [map_add]
    abel
  obtain ⟨path,same,dpath⟩ := exists_derivExtension_Icc hT rate
  have pathContinuous : ContinuousOn path (Icc 0 T) := fun t ht => (dpath t ht).continuousAt.continuousWithinAt
  have transportContinuous : ContinuousOn R (Icc 0 T) := fun t ht => (hRderiv t ht).continuousWithinAt
  have derivativeContinuous : ContinuousOn dξ (Icc 0 T) := transportContinuous.clm_apply huc
  obtain ⟨z,_,hzD,tracePath⟩ := exists_timeTestGraph hT pathContinuous derivativeContinuous dpath
  have hzT (t : Icc (0:ℝ) T) : trace hT z t = R t (η t) := (tracePath t).trans (same t.property)
  have hzDa : (((z : Graph T E).snd : ℝ → E) =ᵐ[timeMeasure T] dξ) := by
    rw [hzD]
    exact continuousTimeL2_ae derivativeContinuous
  refine ⟨z,?_,?_,hzT,hzDa,?_,?_⟩
  · rw [hzT]
    change R 0 (η 0) = 0
    rw [hη₀,map_zero]
  · rw [hzT]
    change R T (η T) = ξT
    rw [hηT]
    exact hLeft T ⟨hT.le,le_rfl⟩ ξT
  · intro t
    rw [hzT]
    exact hRight t t.property (η t) (hTang t t.property).1
  · filter_upwards [hzDa,ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht hmem
    rw [ht]
    exact hRight t (Ioc_subset_Icc_self hmem) (u t) (hTang t (Ioc_subset_Icc_self hmem)).2

end ChaplyginBlowup.Acoustic
