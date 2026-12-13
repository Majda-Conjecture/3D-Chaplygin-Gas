import ChaplyginBlowup.AcousticEnergyControl
import ChaplyginBlowup.AcousticSourceWork
import ChaplyginBlowup.TimeSobolevSpace

/-! Estimate the original energy work on every subinterval of one
finite-time acoustic trace. The ordinary and annular sources remain split. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 2200000 in
/-- If a fixed weak acoustic trace satisfies the closed energy identity
with its physical split sources, the bound uses only the original
radial envelope and the ordinary and annular budgets of those sources. -/
theorem acoustic_energy_increment_of_mixed_sources {T cMin cMax : ℝ} (h₀ : 0 < cMin)
    (U F W : Variables ℝ) (hU : U.Sobolev (timeMeasure T)) (hF : F.Sobolev (timeMeasure T))
    (hW : W.Sobolev (timeMeasure T))
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (hC : ∀ᵐ z ∂(timeMeasure T).prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z)
    (hD : ∀ᵐ z ∂(timeMeasure T).prod volume, |timePartial c z| ≤ B ‖z.2‖ ∧ ‖fderiv ℝ v z (1,0)‖ ≤ B ‖z.2‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    let τ := timeMeasure T
    let D (z : SpaceTime) := coefficientRate (c z) (timePartial c z) (fderiv ℝ v z (1,0)) (U.q z) (U.p z)
    let A (z : SpaceTime) := energyWork c v U (F+W) z
    let E (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) (U.q (t,x)) (U.p (t,x))
    AEStronglyMeasurable D (τ.prod volume) → AEStronglyMeasurable A (τ.prod volume) →
    (∀ t ∈ Icc 0 T, (∫ r in 0..t, ∫ x, D (r,x)+A (r,x)) = E t-E 0) →
    (⨆ t : Icc 0 T, ENNReal.ofReal (E t)) ≤ ENNReal.ofReal (E 0) +
      (ENNReal.ofReal ((cMin^2)⁻¹+3*cMax^2+1) *
        (2*eLpNorm B 1 (volume.restrict (Ioi 0))*(localEnergy τ U.size)^2) +
      9*ENNReal.ofReal (workConstant cMin cMax) *
        (peakNorm τ U.kinetic*ordinaryNorm τ F.kinetic+localEnergy τ U.size*sourceNorm τ W.kinetic)) := by
  intro τ D A E hDm hAm hIdentity
  have hCoef := spacetime_coefficientRate τ h₀ c v U B (hC.mono fun _ hz => ⟨hz.1,hz.2.1⟩)
    (hD.mono fun _ hz => hz.1) (hD.mono fun _ hz => hz.2) hm hn
  have hWork := mixed_source_work τ h₀ zero_lt_one c v hC U F W hU hF hW
  have hA : (∫⁻ z, ‖A z‖ₑ ∂τ.prod volume) ≤
      9*ENNReal.ofReal (workConstant cMin cMax) *
        (peakNorm τ U.kinetic*ordinaryNorm τ F.kinetic+localEnergy τ U.size*sourceNorm τ W.kinetic) :=
    (lintegral_mono (fun z => le_add_of_nonneg_right (show 0 ≤ ‖momentumWork 1 U (F+W) z‖ₑ from bot_le))).trans hWork
  apply iSup_le
  intro t
  have hτ : (volume : Measure ℝ).restrict (Ioc 0 (t:ℝ)) ≤ τ :=
    Measure.restrict_mono_set _ (Ioc_subset_Ioc_right t.property.2)
  have hInt : ‖E t-E 0‖ₑ ≤ (∫⁻ z, ‖D z‖ₑ ∂τ.prod volume) + ∫⁻ z, ‖A z‖ₑ ∂τ.prod volume := by
    rw [← hIdentity t t.property,intervalIntegral.integral_of_le t.property.1]
    calc
      _ ≤ ∫⁻ r, ‖∫ x, (D (r,x)+A (r,x)) ∂volume‖ₑ ∂(volume : Measure ℝ).restrict (Ioc 0 (t:ℝ)) :=
        enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ r, ∫⁻ x, (‖D (r,x)‖ₑ+‖A (r,x)‖ₑ) ∂volume ∂τ := by
        apply (lintegral_mono' hτ (fun _ => le_rfl)).trans
        apply lintegral_mono
        intro r
        exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (fun x => enorm_add_le _ _))
      _ = ∫⁻ z, (‖D z‖ₑ+‖A z‖ₑ) ∂τ.prod volume := (lintegral_prod _ (hDm.enorm.add hAm.enorm)).symm
      _ = _ := lintegral_add_left' hDm.enorm _
  have hE : ENNReal.ofReal (E t) ≤ ENNReal.ofReal (E 0)+‖E t-E 0‖ₑ := by
    rw [← ofReal_norm,Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (E t-E 0)] : E t ≤ E 0+|E t-E 0|)).trans
      ENNReal.ofReal_add_le
  simpa only [add_assoc] using hE.trans (add_le_add_right (hInt.trans (add_le_add hCoef hA)) (ENNReal.ofReal (E 0)))

end ChaplyginBlowup.Acoustic
