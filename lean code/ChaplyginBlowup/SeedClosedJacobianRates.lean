import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! Matrix identities in eq:flow-time-chain on the closed time slab.
The inverse here is the inverse Jacobian at a particle label. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 1200000 in
private theorem inverse_jacobian_rate
    {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {I : Set ℝ} {F : ℝ → E} {A : E} {t : ℝ}
    (rate : HasDerivWithinAt F (A*F t) I t) (unit : IsUnit (F t)) :
    HasDerivWithinAt (fun s => Ring.inverse (F s)) (-(Ring.inverse (F t)*A)) I t := by
  obtain ⟨u,eq⟩ := unit
  have linear := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [eq] at linear
  have derivative := linear.comp_hasDerivWithinAt t rate
  change HasDerivWithinAt (fun s => Ring.inverse (F s)) (-(↑u⁻¹*(A*F t)*↑u⁻¹)) I t at derivative
  have simplify : -(↑u⁻¹*(A*F t)*↑u⁻¹) = -(Ring.inverse (F t)*A) := by
    rw [← eq,Ring.inverse_unit]
    simp [mul_assoc]
  exact derivative.congr_deriv simplify

set_option maxHeartbeats 7500000 in
/-- Differentiate the spatial velocity gradient along the actual path and
use the first variational equation to differentiate each Jacobian twice. -/
theorem closed_flow_jacobian_time_rates {T : ℝ} {X v : SpaceTime → Space}
    (hT : 0 < T) (flow : ClosedSlabFlowRegularity T X v) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Dv := velocityJacobian v
    let F := velocityJacobian X
    let G := inverseFlowJacobian X
    let A := Dv ∘ flowLift X
    let A₁ (z : SpaceTime) :=
      let q := flowLift X z
      fderivWithin ℝ Dv S q (1,0) +
        fderiv ℝ (fun x => Dv (q.1,x)) q.2 (v q)
    ContDiffOn ℝ ∞ v S →
    ∀ (t : I) x,
      let z : SpaceTime := (t,x)
      HasDerivWithinAt (fun s => A (s,x)) (A₁ z) I (t:ℝ) ∧
      HasDerivWithinAt (fun s => F (s,x)) (A z*F z) I (t:ℝ) ∧
      HasDerivWithinAt (fun s => G (s,x)) (-(G z*A z)) I (t:ℝ) ∧
      HasDerivWithinAt (derivWithin (fun s => F (s,x)) I) ((A₁ z+A z*A z)*F z) I (t:ℝ) ∧
      HasDerivWithinAt (derivWithin (fun s => G (s,x)) I) (G z*(A z*A z-A₁ z)) I (t:ℝ) := by
  intro I S Dv F G A A₁ smooth t x z
  have d : DifferentiableOn ℝ Dv S := (closedSlab_spatialJacobian_time_derivative hT smooth).1.differentiableOn (by simp)
  let q := flowLift X z
  have maps : MapsTo (fun s => flowLift X (s,x)) I S :=
    fun _ hs => ⟨hs,mem_univ _⟩
  have path : HasDerivWithinAt (fun s => flowLift X (s,x)) (1,v q) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (flow.path_rate t x)
  have along : HasDerivWithinAt (fun s => A (s,x))
      (fderivWithin ℝ Dv S q (1,v q)) I (t:ℝ) :=
    (d q ⟨t.property,mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      (t:ℝ) path maps
  have split : fderivWithin ℝ Dv S q (1,v q) = A₁ z := by
    rw [show ((1,v q):SpaceTime) = (1,0)+(0,v q) by simp,map_add]
    exact congrArg (fun M : Space →L[ℝ] (Space →L[ℝ] Space) =>
      fderivWithin ℝ Dv S q (1,0)+M (v q)) (fderiv_spaceSlice d t.property (X z)).symm
  have aRate := along.congr_deriv split
  have fRate (u : I) : HasDerivWithinAt (fun s => F (s,x)) (A (u,x)*F (u,x)) I (u:ℝ) :=
    flow.jacobian_rate u x
  have gRate (u : I) : HasDerivWithinAt (fun s => G (s,x)) (-(G (u,x)*A (u,x))) I (u:ℝ) :=
    inverse_jacobian_rate (fRate u) (flow.jacobian_isUnit u x)
  refine ⟨aRate,fRate t,gRate t,?_,?_⟩
  · have prod := aRate.mul (fRate t)
    have read (s : ℝ) (hs : s ∈ I) : derivWithin (fun q => F (q,x)) I s = A (s,x)*F (s,x) :=
      (fRate ⟨s,hs⟩).derivWithin (uniqueDiffOn_Icc hT s hs)
    apply (prod.congr_of_mem read t.property).congr_deriv
    simp only [z,add_mul,mul_assoc]
  · have prod := ((gRate t).mul aRate).neg
    have read (s : ℝ) (hs : s ∈ I) : derivWithin (fun q => G (q,x)) I s = -(G (s,x)*A (s,x)) :=
      (gRate ⟨s,hs⟩).derivWithin (uniqueDiffOn_Icc hT s hs)
    apply (prod.congr_of_mem read t.property).congr_deriv
    change - (-(G z*A z)*A z+G z*A₁ z) = G z*(A z*A z-A₁ z)
    apply ContinuousLinearMap.ext
    intro w
    simp only [neg_apply,add_apply,mul_apply_eq_comp,neg_add,neg_neg,sub_eq_add_neg,map_add,map_neg]

end ChaplyginBlowup.Seed
