import ChaplyginBlowup.FirstPacketExactParentInverseCaps
import ChaplyginBlowup.FirstPacketActualParentSobolevPaths
import ChaplyginBlowup.FirstPacketParentTimeBudget

/-! The original actual seed supplies its own background trace, closed
Sobolev paths, time budget and low inverse inputs on the first window. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic DerivativeWeight TimeSobolev Helmholtz

/-- Instantiate the parent inverse caps using the retained exact graph
and original first-wave scales. High Sobolev grades remain in their
separate shifted derivative weight; no background path is assumed. -/
theorem exists_first_packet_actual_parent_inverse_inputs (bLin : ℕ) :
    ∃ C₀ C₁ : ℝ, 1 ≤ C₀ ∧ 0 < C₁ ∧
    ∀ {μ Rm L Cw Cf C Kstate R : ℝ} {b : ℕ} {f : Flow},
      0 < μ → μ ≤ 1 → 0 < Rm → 1 ≤ L → 0 ≤ Cw → 0 ≤ Cf → 0 ≤ C →
      Kstate*μ ≤ 1 →
      let X := μ^(-1/(Rm*L))
      let z := X^(1/4:ℝ)
      let S := outerSlowWidth z 0+6*outerSlowWidth z 1
      let Tseed := 6*X^(-(498:ℝ))/μ
      let T := S/μ
      let G := 1+(1+Rm)*Real.log (X^L)
      ∀ hT : 0 < T, T ≤ Tseed →
      SeedMachStateBound Tseed μ Kstate f →
      FirstOuterSeedState true T Tseed (X^L) R G b f (Cw*G) →
      let Ω := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let M := 1+max C massEstimateConstant
      let D := 510+Cw+Cf+C₀*(1+Cw)+Real.log M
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
            ∀ {P : ℝ}, Real.exp (D*G) ≤ P →
              let Kv := lpNorm (velocityJacobian v) ⊤ (slabVolume T)
              2 ≤ P ∧ 1+T+T⁻¹ ≤ P ∧ T ≤ P ∧ T/Real.pi ≤ P ∧
              C ≤ P ∧ massEstimateConstant ≤ P ∧ (3/4:ℝ)⁻¹ ≤ P ∧
              (∀ᵐ w ∂slabVolume T, ‖v w‖ ≤ P ∧ ‖velocityJacobian v w‖ ≤ P) ∧
              Kv ≤ P ∧ 2*Kv ≤ P ∧ Real.exp (Cf*G) ≤ P ∧
              (∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v (t,x)‖ ≤ P) ∧
              weightedInverseBackgroundSobolevNorm (bLin+2) Bg 0 0 ≤ 2*P := by
  obtain ⟨C₀,C₁,hC₀,hC₁,inverse⟩ := exists_first_packet_parent_inverse_caps bLin
  refine ⟨C₀,C₁,hC₀,hC₁,?_⟩
  intro μ Rm L Cw Cf C Kstate R b f hμ hμ₁ hRm hL hCw hCf hC hSpeed
    X z S Tseed T G hT hWindow bounds state Ω M D
  have hX : 1 ≤ X := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hμ hμ₁
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hRm.le (zero_le_one.trans hL)))
  have hG : 1 ≤ G := le_add_of_nonneg_right (mul_nonneg (by linarith only [hRm])
    (Real.log_nonneg (Real.one_le_rpow hX (zero_le_one.trans hL))))
  obtain ⟨Bg,weak,rep,cPath,vPath⟩ := state.closed_parent_sobolev_inputs hT hWindow hG
  refine ⟨Bg,weak,rep,cPath,vPath,?_⟩
  intro v same
  exact inverse hT hG hCw hCf hC
    (first_packet_parent_time_budget hμ hμ₁ hRm hL hWindow) v Bg same
    (fun t x => (bounds ⟨t,⟨t.property.1,t.property.2.trans hWindow⟩⟩ x).1.trans hSpeed)
    state.weighted
    (state.parent.smooth.mono (prod_mono (Icc_subset_Icc_right hWindow) Subset.rfl))
    weak rep

end ChaplyginBlowup.Seed
