import ChaplyginBlowup.LagrangianFlowBounds
import ChaplyginBlowup.LagrangianCoefficientSmoothness
import ChaplyginBlowup.FlowTwoTimeDuhamel

/-! Realize the homogeneous evolution in the two-time Duhamel formula
by the genuine spatial Jacobian of the Chaplygin particle flow. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open EulerLinearDuhamel TimeSobolev

set_option maxHeartbeats 6300000 in
theorem exists_flowJacobianEvolution {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z)) (a : Space)
    (hSlab : ∀ t ∈ Icc 0 T, (t,a) ∈ O) :
    ∃ (B : C(Icc (0:ℝ) T,Space →L[ℝ] Space)) (W : Evolution T hT B),
      (∀ t : Icc (0:ℝ) T, B t = velocityJacobian v (flowLift X (t,a))) ∧
      (∀ t : Icc (0:ℝ) T, W.forward t = velocityJacobian X (t,a)) ∧
      (∀ t : Icc (0:ℝ) T, W.backward t = inverseFlowJacobian X (t,a)) := by
  let I := Icc (0:ℝ) T
  let z (t : I) : SpaceTime := (t,a)
  have hz : Continuous z := continuous_subtype_val.prodMk continuous_const
  have hm : MapsTo z univ O := fun t _ => hSlab t t.property
  let hF := velocityJacobian_contDiffOn hO hX
  let hG := inverseFlowJacobian_contDiffOn hO hX hInv
  let hV := (velocityJacobian_contDiffOn hU hv).comp
    (contDiff_fst.contDiffOn.prodMk hX) hMap
  let F : C(I,Space →L[ℝ] Space) :=
    ⟨velocityJacobian X ∘ z,continuousOn_univ.mp (hF.continuousOn.comp hz.continuousOn hm)⟩
  let G : C(I,Space →L[ℝ] Space) :=
    ⟨inverseFlowJacobian X ∘ z,continuousOn_univ.mp (hG.continuousOn.comp hz.continuousOn hm)⟩
  let B : C(I,Space →L[ℝ] Space) :=
    ⟨(velocityJacobian v ∘ flowLift X) ∘ z,
      continuousOn_univ.mp (hV.continuousOn.comp hz.continuousOn hm)⟩
  refine ⟨B,⟨F,G,?_,?_,?_⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro t
    change velocityJacobian X (t,a) * Ring.inverse (velocityJacobian X (t,a)) = 1
    exact Ring.mul_inverse_cancel _ (hInv _ (hSlab t t.property))
  · intro t
    change Ring.inverse (velocityJacobian X (t,a)) * velocityJacobian X (t,a) = 1
    obtain ⟨D,hD⟩ := hInv _ (hSlab t t.property)
    rw [← hD,Ring.inverse_unit]
    exact D.inv_val
  · intro t
    have h := (flowJacobian_hasDerivAt hO hU hX hv hMap hFlow (hSlab t t.property)).hasDerivWithinAt
      (s := I)
    apply h.congr_of_mem _ t.property
    intro s hs
    simp only [extendPath,traceExtension,projIcc_of_mem hT hs]
    rfl

end ChaplyginBlowup.Acoustic
