import ChaplyginBlowup.RayClosedHistoryCoordinates
import ChaplyginBlowup.RayParticleFixedCarrier
import ChaplyginBlowup.RayParticleHistoryMinimum

/-! Actual fixed-carrier coordinates of a transverse history trajectory.
The pullback uses the inverse Jacobian of the same initialized particle flow. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The physical displacement and amplitude have actual H¹ coordinates in
the fixed initial transverse frame. Both endpoint values and the derivative
are produced from the same particle trajectory. -/
theorem particleFlow_history_fixedCarrier_coordinates {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    {T : ℝ} (hT : 0 < T) {a m₀ : Space}
    (hSlab : ∀ t ∈ Icc 0 T, (t,a) ∈ O)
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
  have invertible (t : ℝ) (ht : t ∈ Icc 0 T) : IsUnit (velocityJacobian X (t,a)) :=
    flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hSlab t ht))).differentiableAt (by simp))
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit hSlab ht).ne'
  exact history_fixedCarrier_coordinates_of_closed_flow_rates hT invertible
    (fun t ht => (flowJacobian_hasDerivAt hO hU hX hv hmap hflow (hSlab t ht)).hasDerivWithinAt)
    Q hOnto hη₀ ξT hηT hη huc hTang

end ChaplyginBlowup.Acoustic
