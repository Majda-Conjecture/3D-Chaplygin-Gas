import ChaplyginBlowup.FirstPacketExactStateFlowAtRadius
import ChaplyginBlowup.ClosedSlabParticleMapsSmooth
import ChaplyginBlowup.ClosedSlabFlowCongruence

/-! Closed joint smoothness and the physical Jacobian budget of the same
two particle maps returned by the packet correction. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 9000 in
set_option maxHeartbeats 22000000 in
theorem FirstPacketExactStateFlowAtRadius.closed_physical_particle_maps
    {T freq R : ℝ} {hT : 0 < T} {hf : 1 ≤ freq} {hR : 1 ≤ R}
    {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ} {Z₀ : SpaceTime → SoundState} {corrected : Flow}
    {Cinv κ₀ Qmax ε C Bphys γ Cq Dq : ℝ}
    (data : FirstPacketExactStateFlowAtRadius hT hf hR q bLin b hb N Z₀ corrected
      Cinv κ₀ Qmax ε C Bphys γ Cq Dq) :
    let G := 1+Real.log freq
    let d₀ := 1+bLin+9
    let k₀ := (8+2*d₀)*(bLin+4)^2+d₀
    let dLow := ((max d₀ (max k₀ 1)+1:ℕ):ℝ)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ∃ (Φ : ℝ → Space ≃ₜ Space) (K : ℝ),
      let X (w : SpaceTime) := Φ w.1 w.2
      let Y (w : SpaceTime) := (Φ w.1).symm w.2
      1 ≤ K ∧ Real.log K ≤ dLow*(Bphys*G) ∧ (∀ x, X (0,x) = x) ∧
      ClosedSlabFlowRegularity T X (Function.uncurry corrected.v) ∧
      ContDiffOn ℝ ∞ X S ∧ ContDiffOn ℝ ∞ Y S ∧
      ∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K := by
  intro G d₀ k₀ dLow I S
  obtain ⟨_slices,_base,_baseTrace,_reflect,_finite,_joint,_trial,_z,u,_U,_ζ,identity,_solves,
    _initial,_decay,_regularity,_parity,_range,_six,_gap,_history,_gate,_price,_accuracy,_constraint,
    _trace,_smooth,_time,_diff,_jet,_weak,_sob,_point,c,v,Bg,g,Φ,_hc,hv,velocitySmooth,_Pc,⟨Pv⟩,
    agrees,_sameX,_sameY,start,regular,distortion,_spatial,_forwardJets,inverseJets⟩ := data
  let X (w : SpaceTime) := Φ w.1 w.2
  let Y (w : SpaceTime) := (Φ w.1).symm w.2
  have inverseC₁ : ContDiffOn ℝ 1 Y S := by
    let L₀ := continuousMultilinearCurryFin0 ℝ Space Space
    have h := L₀.toContinuousLinearEquiv.contDiff.comp_contDiffOn (inverseJets 0)
    apply h.congr
    intro w _
    change Y w = L₀ (iteratedFDeriv ℝ 0 (fun x : Space => Y (w.1,x)) w.2)
    rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply,L₀.apply_symm_apply]
  obtain ⟨smoothX,smoothY⟩ :=
    closedSlab_particleMaps_contDiffOn_of_velocity hT Φ hv Pv regular start velocitySmooth inverseC₁
  have sameVelocity : EqOn (Function.uncurry corrected.v) v S := by
    intro w hw
    rw [identity]
    change (u (projIcc 0 T hT.le w.1) w.2).snd = v (w.1,w.2)
    rw [projIcc_of_mem hT.le hw.1]
    exact (agrees ⟨w.1,hw.1⟩ w.2).2.symm
  have dNonnegative : 0 ≤ dLow := Nat.cast_nonneg _
  have logBound : Real.log g.flow_bound ≤ dLow*(Bphys*G) := calc
    _ ≤ Real.log (g.parameter^dLow) :=
      Real.log_le_log (zero_lt_one.trans_le g.flow_bound_lower) g.flow_bound_parameter
    _ = dLow*Real.log g.parameter := Real.log_rpow (zero_lt_two.trans_le g.parameter_lower) _
    _ ≤ _ := mul_le_mul_of_nonneg_left g.parameter_log dNonnegative
  exact ⟨Φ,g.flow_bound,g.flow_bound_lower,logBound,start,
    regular.congr_closed (fun _ _ => rfl) sameVelocity,smoothX,smoothY,
    fun t x => distortion (t,x) ⟨t.property,mem_univ x⟩⟩

end ChaplyginBlowup.Seed
