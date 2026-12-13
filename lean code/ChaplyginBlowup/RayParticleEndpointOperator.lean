import ChaplyginBlowup.RayParticleHistoryScale
import ChaplyginBlowup.RayHistoryEndpointOperator

/-! The common linear endpoint operator on one actual particle trajectory.
Its bilinear action is the manuscript's projected endpoint form; its full
velocity value minus M Y is the same actual transverse amplitude. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Ray

set_option maxHeartbeats 2500000 in
theorem particleFlow_exists_historyEndpointOperator {O U : Set SpaceTime}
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
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))‖ ≤ CH*h*hOld) :
    let M (t : ℝ) := velocityJacobian v (flowLift X (t, a))
    let H (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t, a)
    ∃ hH : ContinuousOn H (Icc 0 T),
    ∃ V : transversePlane (m T) →ₗ[ℝ] Space,
      (∀ y : transversePlane (m T), ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T,
        ξ 0 = 0 ∧ ξ T = (y : Space) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt ξ (M t (ξ t)+u t) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
        (∀ t ∈ Icc 0 T, ⟪m t, ξ t⟫ = 0 ∧ ⟪m t, u t⟫ = 0) ∧
        (∀ t : Icc (0 : ℝ) T, trace hT w t = ξ t) ∧
        ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T] (fun t => M t (ξ t)+u t) ∧
        V y = M T (y : Space)+u T ∧
        (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
          (∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) →
          historyForm hT hH w η = ⟪V y, trace hT η (rightEndpoint hT.le)⟫) ∧
        0 ≤ historyForm hT hH w w ∧
        historyForm hT hH w w ≤ (11*(2+CM+Real.sqrt CH))*h*‖(y : Space)‖^2) ∧
      (∀ x y : transversePlane (m T), ⟪V x, (y : Space)⟫ = ⟪V y, (x : Space)⟫) ∧
      ∀ y : transversePlane (m T), 0 ≤ ⟪V y, (y : Space)⟫ ∧
        ⟪V y, (y : Space)⟫ ≤ (11*(2+CM+Real.sqrt CH))*h*‖(y : Space)‖^2 := by
  intro M H m
  have hh₁ : 1 ≤ h := hOld₁.trans hOldLe
  have hh : 0 ≤ h := zero_le_one.trans hh₁
  have hHBound' (t : ℝ) (ht : t ∈ Icc 0 T) : ‖H t‖ ≤ CH*h^2 :=
    (hHBound t ht).trans ((mul_le_mul_of_nonneg_left hOldLe (mul_nonneg hCH hh)).trans_eq (by ring))
  have hEnthalpy : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  have hHfield := velocityJacobian_contDiffOn hU (spatialGradient_contDiffOn hU hEnthalpy)
  have hH : ContinuousOn H (Icc 0 T) := fun t ht =>
    (hasDerivAt_flowLift hO hU hX hmap hflow hHfield (hSlab t ht)).continuousAt.continuousWithinAt
  have hSym (t : ℝ) (ht : t ∈ Icc 0 T) : (H t).adjoint = H t :=
    spatialHessian_adjoint_eq hU hEnthalpy (hmap (hSlab t ht))
  have hM (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt M (-(H t+(M t).comp (M t))) t :=
    particleFlow_velocityJacobian_riccati hO hU hX hv hρ hρ₀ hmap hflow hMom (hSlab t ht)
  have hRay := particleFlow_ray hO hU hX hv hmap hflow hinit hSlab hm₀
  have hCoercive' (w : H1 (E := Space) T)
      (hw₀ : trace hT w (leftEndpoint hT.le) = 0) :
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w := by
    rw [historyForm_self_eq_integral]
    exact hCoercive w hw₀
  obtain ⟨V, paths, hVSym, hVBound⟩ := exists_bounded_historyEndpointOperator hT
    (mul_nonneg hCM hh) (mul_nonneg hCH (sq_nonneg h)) hH hSym hM
    (fun t ht => (hRay.2 t ht).2) (fun t ht => (hRay.2 t ht).1)
    hCoercive' hMBound hHBound'
  have hCost : 11*(T⁻¹+1+CM*h+Real.sqrt (CH*h^2)) ≤ (11*(2+CM+Real.sqrt CH))*h := by
    rw [Real.sqrt_mul hCH, Real.sqrt_sq hh]
    nlinarith only [hTime, hh₁]
  refine ⟨hH, V, ?_, hVSym, ?_⟩
  · intro y
    obtain ⟨ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv,
      hV, hBoundary, hNonneg, hUpper⟩ := paths y
    exact ⟨ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv,
      hV, hBoundary, hNonneg,
      hUpper.trans (mul_le_mul_of_nonneg_right hCost (sq_nonneg ‖(y : Space)‖))⟩
  · intro y
    exact ⟨(hVBound y).1, (hVBound y).2.trans
      (mul_le_mul_of_nonneg_right hCost (sq_nonneg ‖(y : Space)‖))⟩

end ChaplyginBlowup.Acoustic
