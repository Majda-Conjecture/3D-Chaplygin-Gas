import ChaplyginBlowup.PreparedPacketExactChildComparisons
import ChaplyginBlowup.SecondPacketCorrectedRadialMoments
import ChaplyginBlowup.SecondPacketRadialMomentAtMach

/-! Use the measured three-term radial difference of the common Newton
child, retaining its actual sharp support cutoff and both weight radii. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 12000000 in
theorem eventually_second_packet_comparison_radial_budget
    (Rcoef Ccoef δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z : ℝ in atTop,
    ∀ {μ T Tbudget Rmean Rcorr Rpacket A M Dq : ℝ} {N : ℕ}
      {cParent cNew : SpaceTime → ℝ} {vParent vNew : SpaceTime → Space},
      0 < μ → μ ≤ 1 → μ⁻¹ ≤ Real.exp (z^(3/2:ℝ)/4) → 0 ≤ Tbudget → μ*Tbudget ≤ 1 →
      0 < Rpacket → 0 < Rmean → 0 < Rcorr →
      2*Rpacket ≤ Real.exp (-7*z^2) →
      Rmean ≤ Real.exp (Rcoef*z^2) → Rcorr ≤ Real.exp (Rcoef*z^2) →
      Dq+4 ≤ (N:ℝ) →
      let f := outerLayerFrequency z 1
      let Cfast := 2*(64*Real.exp 6+1)
      let Afast := Cfast*μ*Real.exp (z^2)
      let J := 6*f^(-(N:ℝ)+Dq)
      A ≤ Afast+Real.exp (Ccoef*z^2)/f → M ≤ Real.exp (Ccoef*z^2)/f^2 →
      PreparedPacketSpatialRadialDifference T Tbudget (5/4) Rmean Rcorr Rpacket A M J
        cParent cNew vParent vNew →
      let ν := (volume : Measure ℝ).restrict (Ioi 0)
      let b (r : ℝ) := A*(Iio (2*Rpacket)).indicator (fun _ => (1:ℝ)) r+
        M*radialPowerEnvelope (5/4) Rmean r+J*radialPowerEnvelope (5/4) Rcorr r
      (∫ r in Ioi (0:ℝ), b r) ≤ outerLayerRadialCost (5*(Cfast+3)) z 1 ∧
        eLpNorm b 1 ν+(ENNReal.ofReal Tbudget)^(3/4:ℝ)*eLpNorm b 4 ν ≤ ENNReal.ofReal (δ*μ^2) := by
  let Cfast := 2*(64*Real.exp 6+1)
  have hCfast : 0 < Cfast := by unfold Cfast; positivity
  have hK : 0 < 5*(Cfast+3) := by positivity
  filter_upwards [eventually_second_packet_corrected_radial_moments Cfast Ccoef Ccoef Rcoef hCfast.le,
    eventually_second_packet_radial_moment_at_mach hK hδ] with z moments budget
  intro μ T Tbudget Rmean Rcorr Rpacket A M Dq N cParent cNew vParent vNew
    hμ hμ₁ mach hT hClock hPacket hMean hCorr diameter meanBound corrBound hN f C Afast J hA hM radial ν b
  obtain ⟨meas,_,positive,hInt,_,_,_⟩ := radial
  let E := Real.exp (Ccoef*z^2)
  let B (r : ℝ) := (Iio (2*Rpacket)).indicator (fun _ => Afast+E/f) r+
    (E/f^2)*radialPowerEnvelope (5/4) Rmean r+J*radialPowerEnvelope (5/4) Rcorr r
  have hE : E ∈ Icc 0 (Real.exp (Ccoef*z^2)) := ⟨Real.exp_nonneg _,le_rfl⟩
  obtain ⟨_,norm₁,norm₄⟩ := moments hμ.le hμ₁ hPacket hMean hCorr diameter meanBound corrBound
    (show Afast ∈ Icc 0 (Cfast*μ*Real.exp (z^2)) from ⟨by dsimp only [Afast]; positivity,le_rfl⟩)
    hE hE hN
  have compare (r : ℝ) : ‖b r‖ ≤ B r := by
    rw [Real.norm_of_nonneg (positive r)]
    have cut : A*(Iio (2*Rpacket)).indicator (fun _ => (1:ℝ)) r ≤
        (Iio (2*Rpacket)).indicator (fun _ => Afast+E/f) r := by
      by_cases h : r ∈ Iio (2*Rpacket)
      · simpa only [indicator_of_mem h,mul_one] using hA
      · simp only [indicator_of_notMem h,mul_zero,le_rfl]
    exact add_le_add (add_le_add cut (mul_le_mul_of_nonneg_right hM
      (radialPowerEnvelope_pos _ _ _).le)) le_rfl
  have h₁ := (eLpNorm_mono_real (μ := ν) (p := 1) compare).trans norm₁
  have h₄ := (eLpNorm_mono_real (μ := ν) (p := 4) compare).trans norm₄
  have budget' := budget hμ mach hT hClock b h₁ h₄
  have hInt' : (∫ r, b r ∂ν) = (eLpNorm b 1 ν).toReal := by
    have h := integral_norm_eq_lintegral_enorm (meas.aestronglyMeasurable (μ := ν))
    simpa only [eLpNorm_one_eq_lintegral_enorm,Real.norm_eq_abs,abs_of_nonneg (positive _)] using h
  have scalar : 0 ≤ (5*(Cfast+3))*Real.exp (-(1/2:ℝ)*z^2) := by positivity
  refine ⟨?_,budget'⟩
  change (∫ r, b r ∂ν) ≤ (5*(Cfast+3))*Real.exp (-(1/2:ℝ)*z^2)
  rw [hInt']
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq (ENNReal.toReal_ofReal scalar)

end ChaplyginBlowup.Seed
