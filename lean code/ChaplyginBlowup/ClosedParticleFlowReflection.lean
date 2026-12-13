import ChaplyginBlowup.PhysicalParticleFlow
import ChaplyginBlowup.LagrangianMassTransport

/-! Reflection preserves the actual particle paths on their original
time interval. Both inverse identities use those same paths. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped NNReal Topology
namespace ChaplyginBlowup.Acoustic

theorem eqOn_closedParticlePaths_of_same_velocity
    {T : ℝ} {K : ℝ≥0} (v : SpaceTime → Space)
    (hLip : ∀ t ∈ Icc (0:ℝ) T, LipschitzWith K (fun x => v (t,x)))
    {f g : ℝ → Space} (hStart : f 0 = g 0)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (v (t,f t)) (Icc 0 T) t)
    (hg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (v (t,g t)) (Icc 0 T) t) :
    EqOn f g (Icc 0 T) := by
  have hRight {p : ℝ → Space}
      (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt p (v (s,p s)) (Icc 0 T) s)
      (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt p (v (s,p s)) (Ici s) s := by
    apply (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
      with r hr hT
    exact ⟨hs.1.trans hr,hT.le⟩
  exact ODE_solution_unique_of_mem_Icc_right (v := fun s y => v (s,y)) (s := fun _ => univ)
    (fun s hs => (hLip s (Ico_subset_Icc_self hs)).lipschitzOnWith)
    (fun s hs => (hf s hs).continuousWithinAt) (hRight hf) (fun _ _ => mem_univ _)
    (fun s hs => (hg s hs).continuousWithinAt) (hRight hg) (fun _ _ => mem_univ _) hStart

/-- Forward and inverse spatial maps coincide for two initialized flows of
the same closed-slab velocity, so their spatial derivative budgets agree. -/
theorem closedParticleFlow_eq_of_same_velocity
    {T : ℝ} {K : ℝ≥0} (v X X' Y Y' : SpaceTime → Space)
    (hLip : ∀ t ∈ Icc (0:ℝ) T, LipschitzWith K (fun x => v (t,x)))
    (hStart : ∀ x, X (0,x) = x) (hStart' : ∀ x, X' (0,x) = x)
    (hODE : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => X (r,x))
      (v (t,X (t,x))) (Icc 0 T) t)
    (hODE' : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => X' (r,x))
      (v (t,X' (t,x))) (Icc 0 T) t)
    (hXY : ∀ t ∈ Icc (0:ℝ) T, ∀ x, X (t,Y (t,x)) = x)
    (hYX' : ∀ t ∈ Icc (0:ℝ) T, ∀ x, Y' (t,X' (t,x)) = x) :
    ∀ t ∈ Icc (0:ℝ) T, (fun x => X (t,x)) = (fun x => X' (t,x)) ∧
      (fun x => Y (t,x)) = (fun x => Y' (t,x)) := by
  have hForward (x : Space) : EqOn (fun s => X (s,x)) (fun s => X' (s,x)) (Icc 0 T) :=
    eqOn_closedParticlePaths_of_same_velocity v hLip ((hStart x).trans (hStart' x).symm)
      (fun t ht => hODE ⟨t,ht⟩ x) (fun t ht => hODE' ⟨t,ht⟩ x)
  intro t ht
  refine ⟨funext fun x => hForward x ht,funext fun x => ?_⟩
  calc
    Y (t,x) = Y' (t,X' (t,Y (t,x))) := (hYX' t ht _).symm
    _ = Y' (t,X (t,Y (t,x))) := congrArg (fun q => Y' (t,q)) ((hForward (Y (t,x)) ht).symm)
    _ = Y' (t,x) := congrArg (fun q => Y' (t,q)) (hXY t ht x)

set_option maxHeartbeats 7000000 in
theorem closedParticleFlow_odd_of_velocity_odd
    {T : ℝ} {K : ℝ≥0} (v X Y : SpaceTime → Space)
    (hLip : ∀ t ∈ Icc (0:ℝ) T, LipschitzWith K (fun x => v (t,x)))
    (hOdd : ∀ t ∈ Icc (0:ℝ) T, ∀ x, v (t,-x) = -v (t,x))
    (hStart : ∀ x, X (0,x) = x)
    (hODE : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun r => X (r,x))
      (v (t,X (t,x))) (Icc 0 T) t)
    (hXY : ∀ t ∈ Icc (0:ℝ) T, ∀ x, X (t,Y (t,x)) = x ∧ Y (t,X (t,x)) = x) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ x, X (t,-x) = -X (t,x) ∧ Y (t,-x) = -Y (t,x) := by
  have hForward (x : Space) : EqOn (fun s => X (s,-x)) (fun s => -X (s,x)) (Icc 0 T) := by
    have hNeg (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivWithinAt (fun r => -X (r,x))
        (v (s,-X (s,x))) (Icc 0 T) s := by
      rw [hOdd s hs]
      exact (hODE ⟨s,hs⟩ x).neg
    exact eqOn_closedParticlePaths_of_same_velocity v hLip (by simp only [hStart])
      (fun s hs => hODE ⟨s,hs⟩ (-x)) hNeg
  intro t ht x
  refine ⟨hForward x ht,?_⟩
  calc
    Y (t,-x) = Y (t,-X (t,Y (t,x))) := by rw [(hXY t ht x).1]
    _ = Y (t,X (t,-Y (t,x))) := congrArg (fun y => Y (t,y)) (hForward (Y (t,x)) ht).symm
    _ = -Y (t,x) := (hXY t ht _).2

private theorem hasFDerivAt_reflected_odd_slice {X : SpaceTime → Space} {t : ℝ}
    (hOdd : ∀ x, X (t,-x) = -X (t,x))
    {x : Space} (hD : DifferentiableAt ℝ (fun y => X (t,y)) x) :
    HasFDerivAt (fun y => X (t,y)) (velocityJacobian X (t,x)) (-x) := by
  let f (y : Space) := X (t,y)
  let L := fderiv ℝ f x
  have hF : HasFDerivAt f L (-(-x)) := by rw [neg_neg]; exact hD.hasFDerivAt
  have h := (hF.comp (-x) (hasFDerivAt_id (-x)).neg).neg
  have hRep : (fun y => -f (-y)) = f := funext fun y => by change -X (t,-y) = X (t,y); rw [hOdd,neg_neg]
  change HasFDerivAt (fun y => -f (-y)) (-(L.comp (-ContinuousLinearMap.id ℝ Space))) (-x) at h
  rw [hRep] at h
  have hL : -(L.comp (-ContinuousLinearMap.id ℝ Space)) = L := by
    ext1 z
    simp only [neg_apply,comp_apply,id_apply,map_neg,neg_neg]
  rw [hL] at h
  exact h

theorem velocityJacobian_reflection_of_odd_slice {X : SpaceTime → Space} {t : ℝ}
    (hOdd : ∀ x, X (t,-x) = -X (t,x))
    {x : Space} (hD : DifferentiableAt ℝ (fun y => X (t,y)) x) :
    velocityJacobian X (t,-x) = velocityJacobian X (t,x) :=
  (hasFDerivAt_reflected_odd_slice hOdd hD).fderiv

theorem lagrangianMass_reflection_of_odd_slice {X : SpaceTime → Space} {ρ : SpaceTime → ℝ} {t : ℝ}
    (hOdd : ∀ x, X (t,-x) = -X (t,x)) (hEven : ∀ x, ρ (t,-x) = ρ (t,x))
    {x : Space} (hD : DifferentiableAt ℝ (fun y => X (t,y)) x) :
    lagrangianMass X ρ (t,-x) = lagrangianMass X ρ (t,x) := by
  have hJ := velocityJacobian_reflection_of_odd_slice hOdd hD
  change fderiv ℝ (fun y => X (t,y)) (-x) = fderiv ℝ (fun y => X (t,y)) x at hJ
  have hD' := (hasFDerivAt_reflected_odd_slice hOdd hD).differentiableAt
  have hDet : Piola.jacobian (fun y => X (t,y)) (-x) = Piola.jacobian (fun y => X (t,y)) x := by
    rw [Piola.jacobian_eq_matrix hD',Piola.jacobian_eq_matrix hD,hJ]
  unfold lagrangianMass flowLift
  change ρ (t,X (t,-x))*_ = ρ (t,X (t,x))*_
  rw [hOdd,hEven,hDet]

end ChaplyginBlowup.Acoustic
