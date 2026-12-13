import ChaplyginBlowup.SoundWeightedRateGrowth

/-! The quantitative bound used at both derivative levels of the same
weighted inverse. The sole high background norm multiplies low solution data. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 21000000 in
theorem exists_soundWeightedRate_tame_coarse :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {T a R : ℝ} (_hT : 0 ≤ T) (_hR : 1 ≤ R) (_ha : |a| ≤ (3:ℝ)/2)
        {b n : ℕ}, 3 ≤ b → b ≤ n →
      ∀ (base : AcousticFibre), ‖base‖ ≤ 1 →
      ∀ (z u f : Icc (0:ℝ) T → Space → AcousticFibre)
        (Z U F V : List Space → Trace T EnergySpace),
      (∀ t, ContDiff ℝ ∞ (z t)) → (∀ t, ContDiff ℝ ∞ (u t)) →
      (∀ m, HasContinuousBoundedSpatialDerivativesTo m z) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => Z w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => F w t)) →
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => V w t)) →
      (∀ t, (Z [] t : Space → AcousticFibre) =ᵐ[volume] z t) →
      (∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] u t) →
      (∀ t, (F [] t : Space → AcousticFibre) =ᵐ[volume] f t) →
      ∀ {Z₀ U₀ : ℝ}, 0 < Z₀ → 0 < U₀ →
      ‖spatialSobolevTraceSize Z b‖ ≤ Z₀ → ‖spatialSobolevTraceSize U (b+1)‖ ≤ U₀ →
      let J (i : Fin 3) (t : Icc (0:ℝ) T) (x : Space) :=
        fderiv ℝ (u t) x (axis i)-(conjugatingLogGradient a R x i) • u t x
      let P (i : Fin 3) := soundPrincipal (axis i)
      (∀ t, (V [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        f t x+∑ i : Fin 3, (P i base (J i t x)+P i (z t x) (J i t x)+
          P i (u t x) (fderiv ℝ (z t) x (axis i)))) →
      ‖spatialSobolevTraceSize V n‖ ≤
        C*(2:ℝ)^(8*(n+1)^2)*(‖spatialSobolevTraceSize F n‖+
          (1+Z₀)*‖spatialSobolevTraceSize U (n+1)‖+‖spatialSobolevTraceSize Z (n+1)‖*U₀) := by
  obtain ⟨D,hD,hBound⟩ := exists_soundWeightedRate_tame_bound
  refine ⟨12*(D+1),by linarith only [hD],?_⟩
  intro T a R hT hR ha b n hb hbn base hBase z u f Z U F V hz hu hzW hZ hU hF hV hz₀ hu₀ hf₀
    Z₀ U₀ hZpos hUpos hZlow hUlow J P hV₀
  exact (hBound hT hR hb hbn base z u f Z U F V hz hu hzW hZ hU hF hV hz₀ hu₀ hf₀
    hZpos hUpos hZlow hUlow hV₀).trans (soundWeightedRateBudget_le ha hR hD.le
      (norm_nonneg _) hZpos.le (norm_nonneg _) hUpos.le (norm_nonneg _) hbn base hBase)

end ChaplyginBlowup.Acoustic
