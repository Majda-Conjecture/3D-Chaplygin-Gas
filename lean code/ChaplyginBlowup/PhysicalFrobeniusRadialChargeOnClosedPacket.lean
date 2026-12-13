import ChaplyginBlowup.ClosedRadialGradientOnSameNewtonChild
import ChaplyginBlowup.OuterRadialMomentsOnThePrescribedSchedule
import ChaplyginBlowup.PhysicalGradientFrobenius

/-! The physical gradient array and the positive-half-line radial moments use
one and the same envelope through the child's own right endpoint. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace ChaplyginBlowup.Seed
open Acoustic

/-- The Frobenius conversion is charged to the envelope itself before its two
moments are evaluated. The time length in their weighted sum may be the fixed
seed-clock length used for the next packet. -/
theorem eventually_closed_packet_radial_array_and_moments {D : ℝ} (hD : 0 < D)
    (coefficientCost radiusCost : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4 : ℝ)
      ∀ {j q N k : ℕ} {shear cost leading coefficient Rpacket Rmean Rcorr loss aw err : ℝ}
        {parent : ExactOuterLayer μ z j} {child : ExactOuterLayer μ z (j+1)}
        {trial : SpaceTime → SoundState} (step : ExactOuterLayerUpdate q shear cost parent child)
        (corr : ClosedSeedNewtonSolution trial parent.nextPacketStop aw Rcorr err k),
        let u := outerFastScale z j
        let freq := outerLayerFrequency z j
        let b := (2:ℝ) • step.envelope
        let ν := (volume : Measure ℝ).restrict (Ioi 0)
        let price := outerLayerRadialCost (10*(leading+3)) z j
        child.flow = corr.flow → 0 ≤ leading → 0 < Rpacket → 0 < Rmean → 0 < Rcorr →
        loss+4 ≤ (N:ℝ) → 2*Rpacket ≤ Real.exp (-7*u) →
        Rmean ≤ Real.exp (radiusCost*u) → Rcorr ≤ Real.exp (radiusCost*u) →
        coefficient ≤ Real.exp (coefficientCost*(u^2)^(5/8 : ℝ)) →
        (∀ r ∈ Ioi (0:ℝ), step.envelope r ≤
          (leading*μ*Real.exp u+coefficient/freq)*(Ico 0 (2*Rpacket)).indicator (fun _ => (1:ℝ)) r +
          (coefficient/freq^2)*radialPowerEnvelope (5/4) Rmean r +
          (coefficient*freq^(-(N:ℝ)+loss))*radialPowerEnvelope (5/4) Rcorr r) →
        (∀ t ∈ Icc (0:ℝ) parent.nextPacketStop, ∀ x,
          jacobianSize (fun y => child.flow.v t y-parent.flow.v t y) x +
            ‖fderiv ℝ (fun y => (child.flow.ρ t y)⁻¹-(parent.flow.ρ t y)⁻¹) x‖ ≤ b ‖x‖) ∧
        eLpNorm b 1 ν ≤ ENNReal.ofReal price ∧ eLpNorm b 4 ν ≤ ENNReal.ofReal price ∧
        ∀ τ : ℝ, 0 ≤ τ → eLpNorm b 1 ν + (ENNReal.ofReal τ)^(3/4:ℝ)*eLpNorm b 4 ν ≤
          ENNReal.ofReal (outerRadialClockCharge (10*(leading+3)) z τ j) := by
  obtain ⟨Z, _, closed⟩ := exists_closed_radial_gradient_on_same_newton_child
  have xGrows := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ)<0) hD)
  have zGrows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp xGrows
  filter_upwards [eventually_outer_radial_frequency_payments hD coefficientCost radiusCost,
    zGrows.eventually (eventually_ge_atTop Z), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds zero_lt_one)]
    with μ scale large positive small
  intro z j q N k shear cost leading coefficient Rpacket Rmean Rcorr loss aw err parent child
    trial step corr u freq b ν price same hLead hPacket hMean hCorr cut support meanCap corrCap coef raw
  have hμ : 0 < μ := positive
  obtain ⟨hu, payCoef, payRadius⟩ := scale j
  obtain ⟨oneMoment, fourMoment, clockMoment⟩ :=
    update_radial_moments_at_prescribed_frequency step hμ.le small hLead hPacket hMean hCorr cut
      hu support (meanCap.trans payRadius) (corrCap.trans payRadius) (coef.trans payCoef) raw
  have twice (p : ℝ≥0∞) : eLpNorm b p ν = (2:ℝ≥0∞)*eLpNorm step.envelope p ν := by
    simp only [b,eLpNorm_const_smul,Real.enorm_of_nonneg (show (0:ℝ) ≤ 2 from zero_le_two),
      ENNReal.ofReal_ofNat]
  have twicePrice : (2:ℝ≥0∞)*ENNReal.ofReal (outerLayerRadialCost (5*(leading+3)) z j) =
      ENNReal.ofReal price := by
    rw [←ENNReal.ofReal_ofNat 2, ←ENNReal.ofReal_mul zero_le_two]
    congr 1
    dsimp only [price,outerLayerRadialCost]
    ring
  refine ⟨fun t ht x => jacobianSize_add_gradientNorm_le_of_opNorm (closed step corr hμ large same t ht x),
    ?_, ?_, ?_⟩
  · rw [twice 1, ←twicePrice]
    exact mul_le_mul' le_rfl oneMoment
  · rw [twice 4, ←twicePrice]
    exact mul_le_mul' le_rfl fourMoment
  intro τ hτ
  rw [twice 1, twice 4, mul_left_comm ((ENNReal.ofReal τ)^(3/4:ℝ)) (2:ℝ≥0∞), ←mul_add]
  calc
    _ ≤ (2:ℝ≥0∞)*ENNReal.ofReal (outerRadialClockCharge (5*(leading+3)) z τ j) :=
      mul_le_mul' le_rfl (clockMoment τ hτ)
    _ = _ := by
      rw [←ENNReal.ofReal_ofNat 2, ←ENNReal.ofReal_mul zero_le_two]
      congr 1
      unfold outerRadialClockCharge
      ring

end ChaplyginBlowup.Seed
