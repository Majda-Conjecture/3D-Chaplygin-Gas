import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.AcousticWeightedForces

/-! In eq:flow-time-chain each forward matrix rate is a derivative of
the same map. This reads the first two rates of a spatial Jacobian as
the spatial Jacobians of the first two time derivatives, up to both
time faces of the closed slab. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem closed_slab_time_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {F : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let d (z : SpaceTime) := fderivWithin ℝ F S z (1,0)
    ContDiffOn ℝ ∞ F S →
    ContDiffOn ℝ ∞ d S ∧ ∀ (t : I) x, derivWithin (fun s => F (s,x)) I (t:ℝ) = d (t,x) := by
  intro I S d sm
  have uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ⟨(sm.fderivWithin uniq (m := ∞) (by simp)).clm_apply contDiffOn_const,?_⟩
  intro t x
  let l (s : ℝ) : SpaceTime := (s,x)
  have advance : HasDerivWithinAt l (1,0) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
  have maps : MapsTo l I S := fun _ hs => ⟨hs,mem_univ x⟩
  have fr : HasFDerivWithinAt F (fderivWithin ℝ F S (t,x)) S (t,x) :=
    (sm.differentiableOn (by simp) (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
  exact (fr.comp_hasDerivWithinAt (t:ℝ) advance maps).derivWithin (uniqueDiffOn_Icc hT t t.property)

theorem closed_slab_first_two_time_derivatives {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {F : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ F S →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => derivWithin (fun s => F (s,z.2)) I z.1) S ∧
      ContDiffOn ℝ ∞ (fun z : SpaceTime =>
        derivWithin (derivWithin (fun s => F (s,z.2)) I) I z.1) S := by
  intro I S smooth
  obtain ⟨q₁,r₁⟩ := closed_slab_time_direction hT smooth
  have first : ContDiffOn ℝ ∞ (fun z : SpaceTime => derivWithin (fun s => F (s,z.2)) I z.1) S :=
    q₁.congr (fun z hz => r₁ ⟨z.1,hz.1⟩ z.2)
  obtain ⟨q₂,r₂⟩ := closed_slab_time_direction hT first
  exact ⟨first,q₂.congr (fun z hz => r₂ ⟨z.1,hz.1⟩ z.2)⟩

set_option maxHeartbeats 7400000 in
theorem closed_time_derivatives_spatialJacobian {T : ℝ} (hT : 0 < T) {F : SpaceTime → Space} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let F₁ (z : SpaceTime) := derivWithin (fun s => F (s,z.2)) I z.1
    let F₂ (z : SpaceTime) := derivWithin (derivWithin (fun s => F (s,z.2)) I) I z.1
    let J := velocityJacobian F
    ContDiffOn ℝ ∞ F S →
    ContDiffOn ℝ ∞ F₁ S ∧ ContDiffOn ℝ ∞ F₂ S ∧
      ∀ (t : I) x, derivWithin (fun s => J (s,x)) I (t:ℝ) = velocityJacobian F₁ (t,x) ∧
        derivWithin (derivWithin (fun s => J (s,x)) I) I (t:ℝ) = velocityJacobian F₂ (t,x) := by
  intro I S F₁ F₂ J sm
  obtain ⟨sF₁,sF₂⟩ := closed_slab_first_two_time_derivatives hT sm
  have commute {U : SpaceTime → Space} (reg : ContDiffOn ℝ ∞ U S) (t : I) (x : Space) :
      derivWithin (fun s => velocityJacobian U (s,x)) I (t:ℝ) =
        fderiv ℝ (fun y => derivWithin (fun s => U (s,y)) I (t:ℝ)) x := by
    obtain ⟨sr,sym⟩ := closedSlab_spatialJacobian_time_derivative hT reg
    obtain ⟨_,readJ⟩ := closed_slab_time_direction hT sr
    obtain ⟨_,readU⟩ := closed_slab_time_direction hT reg
    exact (readJ t x).trans ((sym (t,x) ⟨t.property,mem_univ x⟩).trans
      (congrArg (fun A : Space → Space => fderiv ℝ A x) (funext fun y => (readU t y).symm)))
  refine ⟨sF₁,sF₂,fun t x => ⟨commute sm t x,?_⟩⟩
  have hEq : EqOn (derivWithin (fun s => J (s,x)) I) (fun s => velocityJacobian F₁ (s,x)) I :=
    fun u hu => commute sm ⟨u,hu⟩ x
  rw [derivWithin_congr hEq (hEq t.property)]
  exact commute sF₁ t x

end ChaplyginBlowup.Seed
