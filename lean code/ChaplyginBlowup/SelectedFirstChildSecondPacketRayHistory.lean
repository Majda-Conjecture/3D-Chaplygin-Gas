import ChaplyginBlowup.SecondPacketActivationRayHistory
import ChaplyginBlowup.SelectedFirstChildPositiveHistory
import ChaplyginBlowup.SlowPacketHessianArrayNorm

/-! The actual next-packet flow, physical derivative budgets and
positive transverse history with the previous layer's prescribed frame. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Keep the particle maps explicit so further conditions can be
proved on this same family of paths and labels. -/
def FirstChildSecondRayParticleData {μ z : ℝ} (child : ExactOuterLayer μ z 1)
    (U R Bflow Cnext seedTime absolute budget : ℝ) (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let T := child.nextPacketStop
  let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let X (w : SpaceTime) := Φ w.1 w.2
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  ∃ D : ℝ, 1 ≤ D ∧ Real.log D ≤ Bflow ∧ (∀ x, Φ 0 x = x) ∧
    ClosedSlabFlowRegularity T X (Function.uncurry child.flow.v) ∧
    ContDiffOn ℝ ∞ X slab ∧ ContDiffOn ℝ ∞ Y slab ∧
    (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian X (t,x)‖ ≤ D ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ D) ∧
    FirstOuterScheduledPhysicalJets U R (outerFastScale z 1) child.flow Φ ∧
    (∀ r : ℝ, 1 ≤ r → NextPacketParentDerivativeClass T r (outerFastScale z 2) Cnext child.flow Φ) ∧
    SlowParticleHistoryAction μ (μ*child.target) seedTime absolute budget child.flow Φ ∧
    (∀ (τ : Icc (0:ℝ) (μ*T)) x,
      spatialMatrixFrobeniusNorm (slowPressureSpatialHessian μ child.flow (τ,x)) ≤ 2*absolute) ∧
    SecondPacketActivationRayHistory child Φ

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 14500 in
set_option maxHeartbeats 25000000 in
theorem SelectedFirstChildOnSeedClock.exists_second_packet_ray_history
    {s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime Dparent E : ℝ}
    {Cprofile : ℕ → ℝ} {Cnext Bphys γ εsolver Csolver Cq Dq : ℝ}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {budget μ : ℝ}
    (selected : SelectedFirstChildOnSeedClock s η Rm Cmajor L Dinit Kstate Ch Cflow Cweighted Ctime
      Dparent E Cprofile Cnext Bphys γ εsolver Csolver Cq Dq q bLin b hb N budget μ)
    (small : budget ≤ 1) :
    let X := μ^(-1/(Rm*L))
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let seedTime := 6*X^(-(498:ℝ))
    let C := max Ch 96
    let C_H := C+2*C*(64*Real.exp 6+1)+3
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    let Bflow := (dLow*Bphys)*(1+Real.log (outerLayerFrequency z 0))
    ∃ (child : ExactOuterLayer μ z 1) (R : ℝ) (Φ : ℝ → Space ≃ₜ Space), 1 ≤ R ∧
      FirstChildOnNextPacketWindow child (S/μ) R Bflow Cnext ∧
      ExactPhysicalPacketCurvature (S/μ) (C_H*(μ^2*outerShearSize z 0*outerShearSize z 1)) (1/8) child.flow ∧
      (∀ w ∈ Icc (0:ℝ) child.nextPacketStop ×ˢ (univ : Set Space),
        let c := (child.flow.ρ w.1 w.2)⁻¹
        (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
          ‖child.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c) ∧
      NextPacketFiniteStateMargins child ∧
      FirstChildSecondRayParticleData child (S/μ) R Bflow Cnext seedTime
        (C_H*outerShearSize z 0*outerShearSize z 1) budget Φ := by
  intro X z S seedTime C C_H d₀ k₀ dLow Bflow
  obtain ⟨child,R,hR,window,physical,curvature,parent,finite⟩ := selected.exists_second_packet_state_margin
  obtain ⟨hμ,_hμ₁,_hX,_old,_seed,_initial,_state,_hess,inside,_others⟩ := selected
  have seedClock : S ≤ seedTime := ((div_lt_div_iff_of_pos_right hμ).mp inside).le
  obtain ⟨Φ,D,hD,logD,start,regular,smoothX,smoothY,jac,jets,classes,action⟩ :=
    window.particle_history physical curvature hμ seedClock small
  have stop : μ*child.nextPacketStop ≤ S := by
    rw [mul_comm]
    exact (le_div_iff₀ hμ).mp window.2.2.2.2.2.1.le
  exact ⟨child,R,Φ,hR,window,physical,parent,finite,D,hD,logD,start,regular,smoothX,smoothY,jac,jets,classes,
    action,fun τ x => curvature.spatial_hessian_array_bound ⟨τ,τ.property.1,τ.property.2.trans stop⟩ x,
    window.activation_ray_history physical regular start hμ action⟩

end ChaplyginBlowup.Seed
