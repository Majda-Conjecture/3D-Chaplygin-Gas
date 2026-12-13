import ChaplyginBlowup.AcousticCurlFiniteTimeFlow
import ChaplyginBlowup.FlowJacobianEvolution

/-! The same particle paths give the continuous flow and Jacobian families
for the two-time Duhamel formula under finite time regularity. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral EulerLinearDuhamel

structure ClosedSlabFlowRegularity (T : ℝ) (X v : SpaceTime → Space) : Prop where
  continuous_position : ContinuousOn X (Icc 0 T ×ˢ (univ : Set Space))
  continuous_forward : ContinuousOn (velocityJacobian X) (Icc 0 T ×ˢ (univ : Set Space))
  continuous_gradient : ContinuousOn (velocityJacobian v ∘ flowLift X) (Icc 0 T ×ˢ (univ : Set Space))
  path_rate : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x))
    (v (t,X (t,x))) (Icc 0 T) (t:ℝ)
  jacobian_rate : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => velocityJacobian X (s,x))
    (velocityJacobian v (flowLift X (t,x))*velocityJacobian X (t,x)) (Icc 0 T) (t:ℝ)
  jacobian_isUnit : ∀ (t : Icc (0:ℝ) T) x, IsUnit (velocityJacobian X (t,x))

theorem ClosedSlabFlowRegularity.continuous_inverse {T : ℝ} {X v : SpaceTime → Space}
    (h : ClosedSlabFlowRegularity T X v) :
    ContinuousOn (inverseFlowJacobian X) (Icc 0 T ×ˢ (univ : Set Space)) := by
  intro z hz
  have hi := differentiableAt_inverse (𝕜 := ℝ) (h.jacobian_isUnit ⟨z.1,hz.1⟩ z.2)
  exact hi.continuousAt.comp_continuousWithinAt (h.continuous_forward z hz)

set_option maxHeartbeats 8500000 in
theorem closedSlabFlowRegularity_of_particlePaths {T : ℝ} (hT : 0 < T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {X v : SpaceTime → Space} {P : Space → Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hAV : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (A.superposition (P x)))
    (hInv : ∀ (t : Icc (0:ℝ) T) x, IsUnit (velocityJacobian X (t,x))) :
    ClosedSlabFlowRegularity T X v := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let W (t : ℝ) (x : Space) := traceExtension hT.le (P x) t
  have hw (t : ℝ) (ht : t ∈ I) : W t = fun x => X (t,x) := funext fun x => by
    simpa only [W,traceExtension,projIcc_of_mem hT.le ht] using hPX x ⟨t,ht⟩
  have hW : Continuous (fun z : SpaceTime => W z.1 z.2) := by
    let L := continuousMultilinearCurryFin0 ℝ Space Space
    have h := (particleFlowSpatialJets_hasDerivWithinAt hT.le A hP hEq 0).1
    exact (L.continuous.comp h).congr (fun z => by
      change L (iteratedFDeriv ℝ 0 (W z.1) z.2) = W z.1 z.2
      rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,L.apply_symm_apply])
  have hX : ContinuousOn X S := hW.continuousOn.congr (fun z hz => (congrFun (hw z.1 hz.1) z.2).symm)
  have hFraw : Continuous (fun z : SpaceTime => fderiv ℝ (W z.1) z.2) := by
    let L := continuousMultilinearCurryFin1 ℝ Space Space
    have h := (particleFlowSpatialJets_hasDerivWithinAt hT.le A hP hEq 1).1
    exact (L.continuous.comp h).congr (fun z => by
      apply ContinuousLinearMap.ext
      intro e
      change L (iteratedFDeriv ℝ 1 (W z.1) z.2) e = _
      rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply] <;> rfl)
  have hF : ContinuousOn (velocityJacobian X) S := hFraw.continuousOn.congr (fun z hz => by
    change fderiv ℝ (fun x => X (z.1,x)) z.2 = fderiv ℝ (W z.1) z.2
    rw [hw z.1 hz.1])
  have hAraw : Continuous (fun z : SpaceTime => A.derivative.field (projIcc 0 T hT.le z.1) (W z.1 z.2)) := by
    have hEval : Continuous (fun p : (Space →ᵇ (Space →L[ℝ] Space)) × Space => p.1 p.2) :=
      continuous_eval
    exact hEval.comp
      ((A.derivative.field.continuous.comp (continuous_projIcc.comp continuous_fst)).prodMk hW)
  have hA : ContinuousOn (velocityJacobian v ∘ flowLift X) S := hAraw.continuousOn.congr (fun z hz => by
    have ht : z.1 ∈ I := hz.1
    let t : I := ⟨z.1,ht⟩
    change velocityJacobian v (flowLift X z) =
      A.derivative.field (projIcc 0 T hT.le z.1) (W z.1 z.2)
    rw [projIcc_of_mem hT.le ht,hw z.1 ht]
    change fderiv ℝ (fun y => v (z.1,y)) (X z) = A.derivativeField t (X z)
    have hRep : (A.field t : Space → Space) = fun y => v (z.1,y) := funext (hAV t)
    exact (congrArg (fun f : Space → Space => fderiv ℝ f (X z)) hRep.symm).trans
      (A.derivativeField_eq t (X z)).symm)
  have hRates (x : Space) := flowJacobian_timeRate_of_particlePaths hT A hP hPX hAV hEq x
  exact ⟨hX,hF,hA,fun t x => (hRates x).2.2.1 t t.property,
    fun t x => (hRates x).2.2.2 t t.property,hInv⟩

theorem exists_flowJacobianEvolution_of_closedRates {T : ℝ} (hT : 0 ≤ T)
    {X v : SpaceTime → Space} (h : ClosedSlabFlowRegularity T X v) (a : Space) :
    ∃ (B : C(Icc (0:ℝ) T,Space →L[ℝ] Space)) (W : Evolution T hT B),
      (∀ t : Icc (0:ℝ) T, B t = velocityJacobian v (flowLift X (t,a))) ∧
      (∀ t : Icc (0:ℝ) T, W.forward t = velocityJacobian X (t,a)) ∧
      (∀ t : Icc (0:ℝ) T, W.backward t = inverseFlowJacobian X (t,a)) := by
  let I := Icc (0:ℝ) T
  let z (t : I) : SpaceTime := (t,a)
  have hz : Continuous z := continuous_subtype_val.prodMk continuous_const
  have hs : MapsTo z univ (I ×ˢ (univ : Set Space)) := fun t _ => ⟨t.property,mem_univ a⟩
  let F : C(I,Space →L[ℝ] Space) :=
    ⟨velocityJacobian X ∘ z,continuousOn_univ.mp (h.continuous_forward.comp hz.continuousOn hs)⟩
  let G : C(I,Space →L[ℝ] Space) :=
    ⟨inverseFlowJacobian X ∘ z,continuousOn_univ.mp (h.continuous_inverse.comp hz.continuousOn hs)⟩
  let B : C(I,Space →L[ℝ] Space) :=
    ⟨(velocityJacobian v ∘ flowLift X) ∘ z,continuousOn_univ.mp (h.continuous_gradient.comp hz.continuousOn hs)⟩
  refine ⟨B,⟨F,G,?_,?_,?_⟩,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro t
    exact Ring.mul_inverse_cancel (velocityJacobian X (t,a)) (h.jacobian_isUnit t a)
  · intro t
    exact Ring.inverse_mul_cancel (velocityJacobian X (t,a)) (h.jacobian_isUnit t a)
  · intro t
    apply (h.jacobian_rate t a).congr_of_mem _ t.property
    intro s hs
    simp only [extendPath,traceExtension,projIcc_of_mem hT hs]
    rfl

end ChaplyginBlowup.Acoustic
