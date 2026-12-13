import ChaplyginBlowup.FirstPacketActualParentInverseInputs

/-! A single actual parent's closed background and inverse input budget.
The shared parameter is fixed before the Mach number is selected. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight TimeSobolev Helmholtz

/-- The actual parent supplies the closed Sobolev paths and all high
background grades. Every velocity representative agrees with this same
parent on the closed slab. This records inputs, not an inverse operator. -/
def FirstOuterSeedParentInverseBudget (bLin : ℕ) (f : Flow)
    (T G Cw Cf C C₁ Pparent : ℝ) : Prop :=
    ∃ hT : 0 < T,
    let Ω := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ∃ Bg : List Space → Trace T EnergySpace,
        (∀ k t, HasSpatialWeakDerivativesTo k (fun l => Bg l t)) ∧
        (∀ t : Icc (0:ℝ) T, (Bg [] t : Space → AcousticFibre) =ᵐ[volume]
          fun x => flowSoundField f (t,x)) ∧
        Nonempty (ClosedBackgroundSobolevPath hT (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) 1) ∧
        Nonempty (ClosedBackgroundSobolevPath hT (Function.uncurry f.v) 0) ∧
        ∀ v : SpaceTime → Space, EqOn v (Function.uncurry f.v) Ω →
          ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ Cw*G ∧
            (∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
              let E := (2*r)^2*Real.exp (C₁*(1+A)*3^16*(θ⁻¹)^15)
              ∀ m, manuscriptBackgroundSobolevNorm m Bg 0 0 ≤
                (1+Sobolev.angularFourierFactor*H*E)*weight m (A+θ*(1+A)) (2*r)) ∧
              let Kv := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
              2 ≤ Pparent ∧ 1+T+T⁻¹ ≤ Pparent ∧ T ≤ Pparent ∧ T/Real.pi ≤ Pparent ∧
              C ≤ Pparent ∧ massEstimateConstant ≤ Pparent ∧ (3/4:ℝ)⁻¹ ≤ Pparent ∧
              (∀ᵐ w ∂slabVolume T, ‖v w‖ ≤ Pparent ∧ ‖velocityJacobian v w‖ ≤ Pparent) ∧
              Kv ≤ Pparent ∧ 2*Kv ≤ Pparent ∧ Real.exp (Cf*G) ≤ Pparent ∧
              (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v (t,x)‖ ≤ Pparent) ∧
              weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ 2*Pparent

end ChaplyginBlowup.Seed
