import ChaplyginBlowup.SecondPacketInverseCoefficientReadout
import ChaplyginBlowup.FirstChildSecondMaterialPhase
import ChaplyginBlowup.ClosedSlabFlowCongruence
import ChaplyginBlowup.FirstPacketParentHessianBudget
import ChaplyginBlowup.PreparedPacketPhaseFlowReadouts
import ChaplyginBlowup.ClosedParticleSupportRadius

/-! The trial's label, parent flow and inverse differential are read
from the same exact parent on the closed second time window. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

set_option maxRecDepth 14000 in
set_option maxHeartbeats 30000000 in
theorem exists_second_packet_trial_parent_map_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ z U Rold Bflow Cnext seedTime absolute budget ζ R : ℝ}
      {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ Ψ : ℝ → Space ≃ₜ Space},
      0 < μ → 1 ≤ R → 0 ≤ Cnext →
      ∀ (window : FirstChildOnNextPacketWindow child U Rold Bflow Cnext),
      FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime →
      let T := child.nextPacketStop
      let hT := window.1.trans (window.2.1.trans window.2.2.2.2.1)
      let I := Icc (0:ℝ) T
      let X (w : SpaceTime) := Ψ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (μ*child.target,0)
        (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint m₀
      let φ (w : SpaceTime) := innerSL ℝ m₀ (Y w)
      let Λ := 1+Bflow+Cnext*(outerFastScale z 2)^(7/16:ℝ)
      EqOn Ψ Φ I →
      ∀ (coeff : ClosedSoundVelocityRepresentatives hT (1/2)
        (fun w : SpaceTime => (child.flow.ρ w.1 w.2)⁻¹) (Function.uncurry child.flow.v)) (W : ℝ),
      C*Λ ≤ W →
      let J := Real.toNNReal (Real.exp W)
      ClosedSlabFlowRegularity T X coeff.V ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ t : I, ContDiff ℝ ∞ (Ψ t : Space → Space) ∧ ContDiff ℝ ∞ ((Ψ t).symm : Space → Space)) ∧
      (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ J ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ J) ∧
      (∀ (t : I) x, ‖iteratedFDeriv ℝ 2 (Ψ t : Space → Space) x‖ ≤ J ∧
        ‖iteratedFDeriv ℝ 2 ((Ψ t).symm : Space → Space) x‖ ≤ J) ∧
      (∀ t : I, LipschitzWith J (Ψ t : Space → Space) ∧ LipschitzWith J ((Ψ t).symm : Space → Space)) ∧
      (∀ t : I, LipschitzWith (J*J) (fun x => inverseFlowJacobian X (t,x))) ∧
      ‖innerSL ℝ m₀‖ = 1 ∧
      (∀ (t : I) y, φ (t,X (t,y)) = (innerSL ℝ m₀) y) ∧
      ∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) ((toDual ℝ Space) (normal (t,x))) x := by
  obtain ⟨C,hC,read⟩ := exists_second_packet_inverse_coefficient_readout 2
  let Cmap := 1+(2:ℝ)^16*C+Real.log 4
  refine ⟨Cmap,by unfold Cmap; positivity [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)],?_⟩
  intro μ z U Rold Bflow Cnext seedTime absolute budget ζ R activationTime child Φ Ψ hμ hR hNext
    window center T hT I X Y m₀ normal φ Λ same coeff W price J
  obtain ⟨D,hD,logD,init,regular,smoothX,smoothY,_,_,_,_,_,history⟩ := center.1
  have normM : ‖m₀‖ = 1 := history.2.2.2.1
  have Λ₁ : 1 ≤ Λ := by
    have hΓ : 0 ≤ Cnext*(outerFastScale z 2)^(7/16:ℝ) :=
      mul_nonneg hNext (Real.rpow_nonneg (by change 0 ≤ (z^2)^2; positivity) _)
    unfold Λ
    linarith only [(Real.log_nonneg hD).trans logD,hΓ]
  obtain ⟨H,r,A,L,hH,hr,hA,hL,logBudget,_,_,_,_,_,_,_,_,_,_,_,_,slice⟩ :=
    read hμ hR window center same coeff
  have expCap : H*weight 2 A r ≤ Real.exp W :=
    (first_packet_parent_order_two_cost hH hr hL Λ₁ logBudget).trans (Real.exp_le_exp.mpr price)
  have lower : H*weight 1 A r ≤ (J:ℝ) := by
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (weight_mono_order hA hr (by decide : 1 ≤ 2)) (zero_le_one.trans hH)).trans expCap
  have orderTwo (t : I) (x : Space) : ‖iteratedFDeriv ℝ 2 (Ψ t : Space → Space) x‖ ≤ J ∧
      ‖iteratedFDeriv ℝ 2 ((Ψ t).symm : Space → Space) x‖ ≤ J := by
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _)]
    exact ⟨(slice 2 (by decide : 0 < (2:ℕ)) t x).1.trans expCap,
      (slice 2 (by decide : 0 < (2:ℕ)) t x).2.trans expCap⟩
  have pairSmooth (t : I) : ContDiff ℝ ∞ (Ψ t : Space → Space) ∧
      ContDiff ℝ ∞ ((Ψ t).symm : Space → Space) := by
    rw [same t.property]
    exact ⟨smoothX.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩),
      smoothY.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)⟩
  have first (t : I) (x : Space) : ‖fderiv ℝ (Ψ t : Space → Space) x‖ ≤ J ∧
      ‖fderiv ℝ ((Ψ t).symm : Space → Space) x‖ ≤ J := by
    have h := slice 1 (by decide : 0 < (1:ℕ)) t x
    rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_one] at h
    exact ⟨h.1.trans lower,h.2.trans lower⟩
  have distort (t : I) : LipschitzWith J (Ψ t : Space → Space) ∧ LipschitzWith J ((Ψ t).symm : Space → Space) := by
    refine ⟨lipschitzWith_of_nnnorm_fderiv_le ((pairSmooth t).1.differentiable (by simp)) ?_,
      lipschitzWith_of_nnnorm_fderiv_le ((pairSmooth t).2.differentiable (by simp)) ?_⟩
    · exact fun x => NNReal.coe_le_coe.mp (first t x).1
    · exact fun x => NNReal.coe_le_coe.mp (first t x).2
  have jacEq (t : I) (x : Space) : inverseFlowJacobian X (t,x) =
      fderiv ℝ ((Ψ t).symm : Space → Space) (Ψ t x) :=
    inverseFlowJacobian_eq_fderiv_symm Ψ t x ((pairSmooth t).1.differentiable (by simp))
      ((pairSmooth t).2.differentiable (by simp))
  have invLip (t : I) : LipschitzWith J (fderiv ℝ ((Ψ t).symm : Space → Space)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (((pairSmooth t).2.fderiv_right (m := ∞) (by simp)).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖fderiv ℝ (fderiv ℝ ((Ψ t).symm : Space → Space)) x‖ ≤ (J:ℝ)
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv (n := 1)]
    exact (orderTwo t x).2
  have hRegular : ClosedSlabFlowRegularity T X coeff.V :=
    regular.congr_closed (fun _ hw => congrArg (fun E : Space ≃ₜ Space => E _) (same hw.1)) coeff.velocity_agree
  obtain ⟨_,_,_,_,phase⟩ := center.profile_particles.actual_material_phase hμ window
  refine ⟨hRegular,fun x => (congrArg (fun E : Space ≃ₜ Space => E x) (same ⟨le_rfl,hT.le⟩)).trans (init x),
    pairSmooth,fun t x => ⟨(first t x).1,by rw [jacEq t x]; exact (first t (Ψ t x)).2⟩,
    orderTwo,distort,?_,(innerSL_apply_norm ℝ m₀).trans normM,?_,fun t x => (phase t x).2.2.1⟩
  · intro t
    simpa only [jacEq t,Function.comp_def] using (invLip t).comp (distort t).1
  · intro t x
    change φ (t,Ψ t x) = (innerSL ℝ m₀) x
    rw [same t.property]
    exact (phase t x).2.1

/-- The actual transported packet radius uses the forward differential's
supremum on the same closed time window. -/
theorem FirstChildSecondCenterData.norm_next_particle_le_closed_sup
    {μ z U Rold Bflow Cnext seedTime absolute budget ζ : ℝ}
    {activationTime : PacketActivationTime z} {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (center : FirstChildSecondCenterData child U Rold Bflow Cnext seedTime absolute budget ζ Φ activationTime) :
    ∀ (t : Icc (0:ℝ) child.nextPacketStop) y,
      ‖Φ t y‖ ≤ closedFlowJacobianSup child.nextPacketStop Φ*‖y‖ := by
  intro t y
  obtain ⟨K,_,_,_,_,smoothX,_,jac,_⟩ := center.1
  let j (u : Icc (0:ℝ) child.nextPacketStop × Space) :=
    ‖velocityJacobian (fun w : SpaceTime => Φ w.1 w.2) (u.1,u.2)‖
  have bdd : BddAbove (Set.range j) := ⟨K,by rintro _ ⟨l,rfl⟩; exact (jac l.1 l.2).1⟩
  have smooth : ContDiff ℝ ∞ (Φ t : Space → Space) :=
    smoothX.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  have bound := (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => smooth.differentiable (by simp) x)
    (fun x _ => show j (t,x) ≤ closedFlowJacobianSup child.nextPacketStop Φ from le_csSup bdd (mem_range_self _))
    (mem_univ 0) (mem_univ y)
  change ‖Φ t y-Φ t 0‖ ≤ closedFlowJacobianSup child.nextPacketStop Φ*‖y-0‖ at bound
  rwa [(center.2.2.1 t t.property).1,sub_zero,sub_zero] at bound

end ChaplyginBlowup.Seed
