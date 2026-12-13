import ChaplyginBlowup.FirstChildSecondPacketAtSpatialCenter
import ChaplyginBlowup.ExactParentMeasuredInverseBudget

/-! The fixed-low and all-order mean inverse estimates use the measured
velocity and sound traces of the exact parent on the next window. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev DerivativeWeight

set_option maxRecDepth 12500 in
set_option maxHeartbeats 16500000 in
theorem exists_second_packet_parent_inverse_sobolev_cost (bLin : ℕ) :
    ∃ C₀ C₁ : ℝ, 1 ≤ C₀ ∧ 0 < C₁ ∧
    ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ : ℝ} {activationTime : PacketActivationTime z} {R' : ℝ}
      {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space},
    1 ≤ R' → FirstChildOnNextPacketWindow child U R Bflow Cnext →
    FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ activationTime →
    let T := child.nextPacketStop
    let B := Cnext*(outerFastScale z 2)^(7/16:ℝ)
    ∀ Bg : List Space → Trace T EnergySpace,
    (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) →
    (∀ t : Icc (0:ℝ) T, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => flowSoundField child.flow (t,x)) →
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ B ∧
      weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ Real.exp (C₀*(1+B)) ∧
      ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
        let D := (2*r)^2*Real.exp (C₁*(1+A)*3^16*(θ⁻¹)^15)
        ∀ m, manuscriptBackgroundSobolevNorm m Bg 0 0 ≤
          (1+Sobolev.angularFourierFactor*H*D)*weight m (A+θ*(1+A)) (2*r) := by
  obtain ⟨C₀,C₁,hC₀,hC₁,measured⟩ := exists_measured_inverse_sobolev_cost_of_spatial bLin
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ activationTime R' child Φ hR window center T B Bg weak rep
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have smooth := window.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,classes,_⟩ := center.1
  obtain ⟨H,r,A,hH,hr,hA,paid,_,state⟩ := classes R' hR
  have jets (t : Icc (0:ℝ) T) : WeightedSpatialJets (5/4) R' A r H
      (fun x => flowSoundField child.flow (t,x)) := by
    simpa only [iteratedDerivWithin_zero] using state t 0 (by decide)
  exact ⟨H,r,A,hH,hr,hA,paid,measured hT (by norm_num) hH hr hA paid jets smooth Bg weak rep⟩

end ChaplyginBlowup.Seed
