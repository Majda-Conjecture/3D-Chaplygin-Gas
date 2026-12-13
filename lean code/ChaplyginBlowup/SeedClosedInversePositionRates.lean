import ChaplyginBlowup.SeedWeightedStateClass
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! The two inverse-position identities of `eq:flow-time-chain` on the
closed time slab. Differentiate the inverse identity along the chosen
particle, then differentiate the resulting spatial Jacobian and velocity
at a fixed physical point. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic

private theorem time_rate_on_seed_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {F : SpaceTime → E}
    (hF : DifferentiableOn ℝ F (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T) (x : Space) :
    HasDerivWithinAt (fun s => F (s,x))
      (fderivWithin ℝ F (Icc (0:ℝ) T ×ˢ (univ : Set Space)) (t,x) (1,0))
      (Icc (0:ℝ) T) (t:ℝ) := by
  let J (s : ℝ) : SpaceTime := (s,x)
  have hJ : HasDerivWithinAt J (1,0) (Icc 0 T) (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
  have maps : MapsTo J (Icc 0 T) (Icc 0 T ×ˢ (univ : Set Space)) :=
    fun _ hs => ⟨hs,mem_univ x⟩
  exact (hF (t,x) ⟨t.property,mem_univ x⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
    (t:ℝ) hJ maps

set_option maxHeartbeats 4500000 in
theorem WeightedSeedStateClass.inverse_position_derivatives_of_ode {T aw R B : ℝ} {f : Flow}
    (hT : 0 < T) (state : WeightedSeedStateClass f T aw R B) (Φ : ℝ → Space ≃ₜ Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let P := velocityJacobian Y
    let g (z : SpaceTime) := -(P z (f.v z.1 z.2))
    (∀ (t : I) x, HasDerivWithinAt (fun q => X (q,x)) (f.v t (X (t,x))) I (t:ℝ)) →
    ContDiffOn ℝ ∞ Y S →
    ∀ (t : I) x,
      HasDerivWithinAt (fun s => Y (s,x)) (g (t,x)) I (t:ℝ) ∧
      HasDerivWithinAt (derivWithin (fun s => Y (s,x)) I)
        (-(velocityJacobian g (t,x) (f.v t x))-P (t,x) (derivWithin (fun s => f.v s x) I (t:ℝ))) I (t:ℝ) := by
  intro I S X Y P g rate sy
  let V (z : SpaceTime) := f.v z.1 z.2
  let DY := fderivWithin ℝ Y S
  have dy : DifferentiableOn ℝ Y S := sy.differentiableOn (by simp)
  have same (t : I) (x : Space) : DY (t,x) (1,0) = g (t,x) := by
    let z : SpaceTime := (t,x)
    let a := (Φ t).symm x
    let L (s : ℝ) : SpaceTime := (s,Φ s a)
    have atPoint : L t = z := Prod.ext rfl ((Φ t).apply_symm_apply x)
    have path : HasDerivWithinAt L (1,V z) I (t:ℝ) := by
      have ode := (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (rate t a)
      change HasDerivWithinAt L (1,V (L t)) I (t:ℝ) at ode
      rwa [atPoint] at ode
    have hY : HasFDerivWithinAt Y (DY z) S (L t) := by
      rw [atPoint]
      exact (dy z ⟨t.property,mem_univ x⟩).hasFDerivWithinAt
    have chain : HasDerivWithinAt (Y ∘ L) (DY z (1,V z)) I (t:ℝ) :=
      hY.comp_hasDerivWithinAt (t:ℝ) path (fun s hs => ⟨hs,mem_univ _⟩)
    have identity : HasDerivWithinAt (Y ∘ L) 0 I (t:ℝ) :=
      (hasDerivWithinAt_const (t:ℝ) I a).congr (fun s _ => (Φ s).symm_apply_apply a)
        ((Φ t).symm_apply_apply a)
    have zero : DY z (1,V z) = 0 :=
      (chain.derivWithin (uniqueDiffOn_Icc hT t t.property)).symm.trans
        (identity.derivWithin (uniqueDiffOn_Icc hT t t.property))
    have space : DY z (0,V z) = P z (V z) := (congrArg
      (fun A : Space →L[ℝ] Space => A (V z)) (fderiv_spaceSlice dy t.property x)).symm
    rw [show ((1,V z):SpaceTime) = (1,0)+(0,V z) by simp,map_add,space] at zero
    exact eq_neg_of_add_eq_zero_left zero
  have first (t : I) (x : Space) : HasDerivWithinAt (fun s => Y (s,x)) (g (t,x)) I (t:ℝ) :=
    (time_rate_on_seed_slice dy t x).congr_deriv (same t x)
  obtain ⟨regular,commutes⟩ := closedSlab_spatialJacobian_time_derivative hT sy
  obtain ⟨ζ,_,_,_,extension,agrees,_⟩ := state
  let π := WithLp.sndL 2 ℝ ℝ Space
  intro t x
  have eqv (s : I) : π (ζ 0 s x) = f.v s x := congrArg π (agrees s x)
  have ext : ContDiff ℝ 2 (fun s : ℝ => π (ζ 0 s x)) :=
    π.contDiff.comp (extension.comp (contDiff_id.prodMk contDiff_const))
  have vdt := (ext.differentiable (by norm_num) (t:ℝ)).hasDerivAt.hasDerivWithinAt (s := I)
  have vdt' : HasDerivWithinAt (fun s => f.v s x)
      (deriv (fun s : ℝ => π (ζ 0 s x)) (t:ℝ)) I (t:ℝ) := by
    exact vdt.congr_of_mem (fun s hs => (eqv ⟨s,hs⟩).symm) t.property
  have trueRate := vdt'.differentiableWithinAt.hasDerivWithinAt
  have jp : fderivWithin ℝ P S (t,x) (1,0) = velocityJacobian g (t,x) :=
    (commutes ((t:ℝ),x) ⟨t.property,mem_univ x⟩).trans
      (congrArg (fun F : Space → Space => fderiv ℝ F x) (funext (same t)))
  have dP := (time_rate_on_seed_slice (regular.differentiableOn (by simp)) t x).congr_deriv jp
  refine ⟨first t x,?_⟩
  have dProd := (dP.clm_apply trueRate).neg
  have read (s : ℝ) (hs : s ∈ I) : derivWithin (fun q => Y (q,x)) I s = g (s,x) :=
    (first ⟨s,hs⟩ x).derivWithin (uniqueDiffOn_Icc hT s hs)
  apply (dProd.congr_of_mem read t.property).congr_deriv
  change -(velocityJacobian g (t,x) (f.v t x) + P (t,x) (derivWithin (fun s => f.v s x) I (t:ℝ))) = _
  abel

theorem WeightedSeedStateClass.inverse_position_derivatives {T aw R B : ℝ} {f : Flow}
    (hT : 0 < T) (state : WeightedSeedStateClass f T aw R B) (Φ : ℝ → Space ≃ₜ Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    let P := velocityJacobian Y
    let g (z : SpaceTime) := -(P z (f.v z.1 z.2))
    ClosedSlabFlowRegularity T X (Function.uncurry f.v) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    ∀ (t : I) x,
      HasDerivWithinAt (fun s => Y (s,x)) (g (t,x)) I (t:ℝ) ∧
      HasDerivWithinAt (derivWithin (fun s => Y (s,x)) I)
        (-(velocityJacobian g (t,x) (f.v t x))-P (t,x) (derivWithin (fun s => f.v s x) I (t:ℝ))) I (t:ℝ) := by
  intro I S X Y P g reg _ sy
  exact state.inverse_position_derivatives_of_ode hT Φ reg.path_rate sy

end ChaplyginBlowup.Seed
