import ChaplyginBlowup.RayParticleHistoryMinimum
import ChaplyginBlowup.RayHistoryComparisonBound

/-! The actual particle-flow history minimizer has a polynomial endpoint
and weak-derivative budget. The competitor and its action estimate are
constructed from the same ray and the same physical velocity and density. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 2000000 in
theorem particleFlow_exists_historyH1_minimizer_with_bound {O U : Set SpaceTime}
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
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hMBound : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t, a))‖ ≤ A)
    (hHBound : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))‖ ≤ B)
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
      Ray.historyForm hT hH w w ≤ 11*(T⁻¹+1+A+Real.sqrt B)*‖Y‖^2 ∧
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤
        11*(T⁻¹+1+A+Real.sqrt B)*‖Y‖^2 ∧
      0 ≤ ⟪M T Y+u T, Y⟫ ∧
      ⟪M T Y+u T, Y⟫ ≤ 11*(T⁻¹+1+A+Real.sqrt B)*‖Y‖^2 := by
  intro M H m
  obtain ⟨hH, ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv, hBoundary, hMinimum⟩ :=
    particleFlow_exists_historyH1_minimizer hO hU hX hv hρ hρ₀ hmap hflow hMom
      hinit hT hSlab hm₀ hCoercive Y hY
  have hMc : ContinuousOn M (Icc 0 T) := fun t ht =>
    (hasDerivAt_flowLift hO hU hX hmap hflow
      (velocityJacobian_contDiffOn hU hv) (hSlab t ht)).continuousAt.continuousWithinAt
  have hRay := particleFlow_ray hO hU hX hv hmap hflow hinit hSlab hm₀
  obtain ⟨η, hη₀, hηT, hηTang, hηBound⟩ :=
    Ray.exists_ray_history_comparison hT hA hB hMc hH
      (fun t ht => (hRay.2 t ht).2) (fun t ht => (hRay.2 t ht).1)
      hMBound hHBound Y hY
  have hUpper := (hMinimum η hη₀ hηT hηTang).1.trans hηBound
  have hw₀ : trace hT w (leftEndpoint hT.le) = 0 :=
    (hwTrace (leftEndpoint hT.le)).trans hξ₀
  have hLower : (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ Ray.historyForm hT hH w w := by
    rw [Ray.historyForm_self_eq_integral]
    exact hCoercive w hw₀
  have hNonneg : 0 ≤ Ray.historyForm hT hH w w :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (sq_nonneg _)).trans hLower
  have hEndpoint : Ray.historyForm hT hH w w = ⟪M T Y+u T, Y⟫ := by
    have h := hBoundary w hw₀ (fun t => by rw [hwTrace]; exact (hTang t t.property).1)
    rw [hwTrace (rightEndpoint hT.le)] at h
    change Ray.historyForm hT hH w w = ⟪M T Y+u T, ξ T⟫ at h
    rw [hξT] at h
    exact h
  exact ⟨hH, ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv,
    hBoundary, hMinimum, hNonneg, hUpper, hLower.trans hUpper,
    hEndpoint ▸ hNonneg, hEndpoint ▸ hUpper⟩

end ChaplyginBlowup.Acoustic
