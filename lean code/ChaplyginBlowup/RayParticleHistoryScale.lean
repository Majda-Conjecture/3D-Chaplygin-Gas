import ChaplyginBlowup.RayParticleHistoryBound

/-! The original history scales give a constant depending only on CM and CH.
The same actual minimizer, amplitude, weak derivative and endpoint quadratic
form retain the bound C₀ h*, without an additional history smallness condition. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 2000000 in
theorem particleFlow_exists_scaled_historyH1_minimizer {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (hinit : ∀ a, X (0, a) = a)
    {T : ℝ} (hT : 0 < T) {a m₀ : Space}
    (hSlab : ∀ t ∈ Icc 0 T, (t, a) ∈ O) (hm₀ : m₀ ≠ 0)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ) * ‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2 -
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
              (traceExtension hT.le (trace hT w) t), traceExtension hT.le (trace hT w) t⟫)
    {h hOld CM CH : ℝ} (hOld₁ : 1 ≤ hOld) (hOldLe : hOld ≤ h)
    (hTime : T⁻¹ ≤ h) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH)
    (hMBound : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t, a))‖ ≤ CM*h)
    (hHBound : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))‖ ≤ CH*h*hOld)
    (Y : Space) (hY : ⟪transportedPhaseCovector X m₀ (T, a), Y⟫ = 0) :
    let M (t : ℝ) := velocityJacobian v (flowLift X (t, a))
    let H (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t, a)
    ∃ hH : ContinuousOn H (Icc 0 T), ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T,
      ξ 0 = 0 ∧ ξ T = Y ∧
      (∀ t ∈ Icc 0 T, HasDerivAt ξ (M t (ξ t)+u t) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u (Ray.amplitudeRhs (M t) (m t) (u t)) t) ∧
      (∀ t ∈ Icc 0 T, ⟪m t, ξ t⟫ = 0 ∧ ⟪m t, u t⟫ = 0) ∧
      (∀ t : Icc (0 : ℝ) T, trace hT w t = ξ t) ∧
      ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T] (fun t => M t (ξ t)+u t) ∧
      (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) →
        Ray.historyForm hT hH w η = ⟪M T Y+u T, trace hT η (rightEndpoint hT.le)⟫) ∧
      (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = Y →
        (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) →
        Ray.historyForm hT hH w w ≤ Ray.historyForm hT hH η η ∧
          (Ray.historyForm hT hH η η = Ray.historyForm hT hH w w ↔ η = w)) ∧
      0 ≤ Ray.historyForm hT hH w w ∧
      Ray.historyForm hT hH w w ≤ (11*(2+CM+Real.sqrt CH))*h*‖Y‖^2 ∧
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤
        (11*(2+CM+Real.sqrt CH))*h*‖Y‖^2 ∧
      0 ≤ ⟪M T Y+u T, Y⟫ ∧
      ⟪M T Y+u T, Y⟫ ≤ (11*(2+CM+Real.sqrt CH))*h*‖Y‖^2 := by
  intro M H m
  have hh₁ : 1 ≤ h := hOld₁.trans hOldLe
  have hh : 0 ≤ h := zero_le_one.trans hh₁
  have hHBound' (t : ℝ) (ht : t ∈ Icc 0 T) : ‖H t‖ ≤ CH*h^2 :=
    (hHBound t ht).trans ((mul_le_mul_of_nonneg_left hOldLe (mul_nonneg hCH hh)).trans_eq (by ring))
  obtain ⟨hH, ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv,
      hBoundary, hMinimum, hNonneg, hUpper, hDerivative, hEnd₀, hEndUpper⟩ :=
    particleFlow_exists_historyH1_minimizer_with_bound hO hU hX hv hρ hρ₀ hmap hflow hMom
      hinit hT hSlab hm₀ hCoercive (mul_nonneg hCM hh) (mul_nonneg hCH (sq_nonneg h))
      hMBound hHBound' Y hY
  have hCost : 11*(T⁻¹+1+CM*h+Real.sqrt (CH*h^2)) ≤ (11*(2+CM+Real.sqrt CH))*h := by
    rw [Real.sqrt_mul hCH, Real.sqrt_sq hh]
    nlinarith only [hTime, hh₁]
  have hBound := mul_le_mul_of_nonneg_right hCost (sq_nonneg ‖Y‖)
  exact ⟨hH, ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv,
    hBoundary, hMinimum, hNonneg, hUpper.trans hBound, hDerivative.trans hBound,
    hEnd₀, hEndUpper.trans hBound⟩

end ChaplyginBlowup.Acoustic
