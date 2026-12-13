import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.SmoothBackgroundSobolevTrace

/-! Finite uniform coefficient jets for the two sound-speed powers
used to pass between the symmetric and kinetic acoustic traces. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open HasContinuousBoundedSpatialDerivativesTo TimeSobolev

set_option maxHeartbeats 12000000 in
/-- Only `m+2` background Sobolev derivatives are needed for the
actual multiplier by the square or inverse square of the sound speed. -/
theorem soundSquareMultiplier_finite_spatial_coefficients_of_background
    (m : ℕ) {T cMin q : ℝ} (hcMin : 0 < cMin) (hq : q = 2 ∨ q = -2)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => c (t,x)))
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hLo : ∀ (t : Icc (0:ℝ) T) x, cMin ≤ c (t,x))
    (G : List Space → Trace T EnergySpace)
    (hG : ∀ t, HasSpatialWeakDerivativesTo (m+2) (fun l => G l t))
    (hG₀ : ∀ t, (G [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => energyPairMap (c (t,x)-1,v (t,x)))
    (Afar P₀ : AcousticFibre →L[ℝ] AcousticFibre) :
    HasContinuousBoundedSpatialDerivativesTo m
      (fun (t : Icc (0:ℝ) T) x => Afar+((c (t,x))^q-1) • P₀) := by
  let I := Icc (0:ℝ) T
  let c₀ (t : I) (x : Space) := c (t,x)
  let g (t : I) (x : Space) := energyPairMap (c₀ t x-1,v (t,x))
  have hg (t : I) : ContDiff ℝ ∞ (g t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hJ := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace
    (n := m) le_rfl G g hg hG hG₀
  have hC := hJ.map (WithLp.fstL 2 ℝ ℝ Space) hg
  have hC' : HasContinuousBoundedSpatialDerivativesTo m c₀ := by
    change HasContinuousBoundedSpatialDerivativesTo m (fun t x => c₀ t x-1) at hC
    simpa only [sub_add_cancel] using hC.add
      (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
      (fun t => (hc t).sub contDiff_const) (fun _ => contDiff_const)
  have hCMul : HasContinuousBoundedSpatialDerivativesTo m (fun t x => c₀ t x*c₀ t x) :=
    hC'.bilinear (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hC' hc hc
  have hC₂ : HasContinuousBoundedSpatialDerivativesTo m (fun t x => (c₀ t x)^2) := by
    simpa only [pow_two] using hCMul
  have hNonneg (t : I) (x : Space) : 0 ≤ c₀ t x := hcMin.le.trans (hLo t x)
  have hPow : HasContinuousBoundedSpatialDerivativesTo m (fun t x => (c₀ t x)^q) := by
    rcases hq with rfl | rfl
    · simpa only [Real.rpow_two] using hC₂
    · have hInv := hC₂.inv (sq_pos_of_pos hcMin) (fun t => (hc t).pow 2)
        (fun t x => pow_le_pow_left₀ hcMin.le (hLo t x) 2)
      simpa only [Real.rpow_neg (hNonneg _ _),Real.rpow_two] using hInv
  have hPowDiff (t : I) : ContDiff ℝ ∞ (fun x => (c₀ t x)^q) :=
    (hc t).rpow_const_of_ne (fun x => (hcMin.trans_le (hLo t x)).ne')
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight P₀
  have hPert := (hPow.sub (HasContinuousBoundedSpatialDerivativesTo.const (1:ℝ))
    hPowDiff (fun _ => contDiff_const)).map L (fun t => (hPowDiff t).sub contDiff_const)
  exact (HasContinuousBoundedSpatialDerivativesTo.const Afar).add hPert
    (fun _ => contDiff_const) (fun t => L.contDiff.comp ((hPowDiff t).sub contDiff_const))

end ChaplyginBlowup.Acoustic
