import ChaplyginBlowup.FirstChildSecondPacketAtSpatialCenter
import ChaplyginBlowup.FirstPacketActualParentRepresentatives
import ChaplyginBlowup.ExactParentCurvatureOnAmbientSlab
import ChaplyginBlowup.ClosedRepresentativeParticleFlow
import ChaplyginBlowup.ClosedSlabFlowCongruence

/-! The next inverse uses one closed exact parent, with consistent
ambient representatives and the inherited physical curvature budget. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Ray Helmholtz

set_option maxRecDepth 14500 in
set_option maxHeartbeats 20500000 in
/-- Given the physical Sobolev paths and small radial bound on this
exact child, choose ambient coefficients for the inverse on its
actual next window. The sound equation and signed curvature remain
those of that child. -/
theorem FirstChildSecondCenterData.closed_inverse_background_of_radial
    {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {absPhys timeBudget : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime)
    (physical : ExactPhysicalPacketCurvature U absPhys timeBudget child.flow) :
    let T := child.nextPacketStop
    let hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let c₀ (p : SpaceTime) := (child.flow.ρ p.1 p.2)⁻¹
    let v₀ := Function.uncurry child.flow.v
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo 3 (fun l => Bg l t)) →
    (∀ t : I, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => flowSoundField child.flow (t,x)) →
    ClosedBackgroundSobolevPath hT c₀ 1 → ClosedBackgroundSobolevPath hT v₀ 0 →
    ∀ {B : ℝ → ℝ}, Measurable B → (∀ r > 0, 0 ≤ B r) →
    (∀ t ∈ Ioo 0 T, ∀ x : Space, 0 < ‖x‖ → ‖fderiv ℝ (fun y => c₀ (t,y)) x‖ ≤ B ‖x‖) →
    eLpNorm B 1 (volume.restrict (Ioi (0:ℝ))) ≤ ENNReal.ofReal (annularDensityThreshold*(1/2)/4) →
    ∃ (A : ClosedSoundVelocityRepresentatives hT (1/2) c₀ v₀) (k : ℝ),
      Nonempty (ClosedBackgroundSobolevPath hT A.C 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT A.V 0) ∧
      SoundEquations (fun t x => A.V (t,x)) (fun t x => A.C (t,x)) T ∧
      (∀ p ∈ S, (1/2:ℝ)+2*(1/64) ≤ A.C p ∧ A.C p ≤ 2-2*(1/64) ∧
        ‖A.V p‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*A.C p) ∧
      0 ≤ k ∧ 1-timeBudget ≤ 1-k*T^2/Real.pi^2 ∧
      (∀ᵐ p ∂slabVolume T, ‖jacobiCurvature (fun w => (A.C w)⁻¹) A.V p‖ ≤ absPhys) ∧
      (∀ᵐ p ∂slabVolume T, ∀ e : Space,
        inner ℝ (effectiveJacobiCurvature (fun w => (A.C w)⁻¹) A.V p e) e ≤ k*‖e‖^2) ∧
      ∀ (t : I) x,
        let enthalpy := chaplyginEnthalpy (fun w => (A.C w)⁻¹)
        let G (p : SpaceTime) := gradient (fun y => enthalpy (p.1,y)) p.2
        ‖velocityJacobian G (t,x)‖ ≤ absPhys ∧ ∀ e : Space,
          inner ℝ (velocityJacobian G (t,x) e) e ≤ k*‖e‖^2 := by
  intro T hT I S c₀ v₀ Bg weak rep Pc Pv B meas nonneg rad size
  have limit := window.2.2.2.2.2.1.le
  have solution := window.2.2.2.2.2.2.1
  have smooth := window.2.2.2.2.2.2.2.1
  have state := center.2.2.2.2.1
  obtain ⟨A⟩ := exists_closed_sound_velocity_representatives hT (by norm_num : (0:ℝ) < 1/2)
    smooth.snd smooth.fst Bg weak rep
    (fun t ht x => (by norm_num : (1/2:ℝ) ≤ 1/2+2*(1/64)).trans (state (t,x) ⟨ht,mem_univ x⟩).1)
    meas nonneg rad size
  have physicalEq := ((solves_iff_sound_equations solution.positiveTime solution.smoothV solution.smoothRho
    solution.positiveRho).mp solution).of_closed_eqOn le_rfl A.sound_eq A.velocity_agree
  obtain ⟨_,_,k,_,_,_,_,_,_,_,_,hk,_,paid,hess⟩ := physical
  have bound (t : I) (x : Space) :
      let H := fderiv ℝ (gradient (fun y : Space => (1-((child.flow.ρ t y)⁻¹)^2)/2)) x
      ‖H‖ ≤ absPhys ∧ ∀ e : Space, inner ℝ (H e) e ≤ k*‖e‖^2 :=
    (hess ⟨t,t.property.1,t.property.2.trans limit⟩ x).2.2
  obtain ⟨raw,eff,H⟩ := solution.curvature_bounds_on_ambient_packet le_rfl bound
    A.C A.V A.sound_eq A.velocity_agree
  have gap := (paid T hT.le limit).2
  rw [(paid T hT.le limit).1,Real.exp_zero,mul_one] at gap
  exact ⟨A,k,⟨Pc.of_eqOn A.sound_eq⟩,⟨Pv.of_eqOn A.velocity_agree⟩,physicalEq,
    fun p hp => by simpa only [A.sound_eq hp,A.velocity_agree hp,Function.uncurry_def] using state p hp,
    hk,gap,raw,eff,H⟩

end ChaplyginBlowup.Seed
