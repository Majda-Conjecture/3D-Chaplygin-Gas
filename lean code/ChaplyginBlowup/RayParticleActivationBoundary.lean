import ChaplyginBlowup.RayParticleEndpointActivation
import ChaplyginBlowup.RayHistoryBoundaryMinimum

/-! Retain the actual boundary action identity of the center activation.
This permits comparison with other constructions of the same history path. -/

noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Ray

set_option maxHeartbeats 2500000 in
theorem particleFlow_exists_history_activation_with_minimum {O U : Set SpaceTime}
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
    (p q : transversePlane (transportedPhaseCovector X m₀ (T, a)))
    (hp : ‖(p : Space)‖ = 1) (hq : ‖(q : Space)‖ = 1)
    (hpq : ⟪(p : Space), (q : Space)⟫ = 0)
    (R : Space →L[ℝ] Space)
    (hShear : ∀ z : Space, velocityJacobian v (flowLift X (T, a)) z =
      (h*⟪(p : Space), z⟫) • (q : Space)+R z)
    (hNeg : ⟪R (p : Space), (p : Space)⟫ < 0)
    (hSmall : ‖R‖ ≤ h/(32*(11*(2+CM+Real.sqrt CH)+1)^2)) :
    let C := 11*(2+CM+Real.sqrt CH)
    let M (t : ℝ) := velocityJacobian v (flowLift X (t, a))
    let H (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t, a)
    ∃ hH : ContinuousOn H (Icc 0 T), ∃ Y : transversePlane (m T),
      ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T,
        ξ 0 = 0 ∧ ξ T = (Y : Space) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt ξ (M t (ξ t)+u t) t) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t) ∧
        (∀ t ∈ Icc 0 T, ⟪m t, ξ t⟫ = 0 ∧ ⟪m t, u t⟫ = 0) ∧
        (∀ t : Icc (0 : ℝ) T, trace hT w t = ξ t) ∧
        ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T] (fun t => M t (ξ t)+u t) ∧
        (∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
          (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
          historyForm hT hH w η = ⟪M T (Y : Space)+u T,trace hT η (rightEndpoint hT.le)⟫) ∧
        ‖(Y : Space)‖ ≤ (8*(C+1)*(4*C*(C+1)+1))/h ∧
        ⟪u T, (q : Space)⟫ = 1 ∧
        -(8*(C+1)^2) ≤ ⟪u T, (p : Space)⟫ ∧ ⟪u T, (p : Space)⟫ ≤ 0 ∧
        0 ≤ historyForm hT hH w w ∧ historyForm hT hH w w ≤ C*h*‖(Y : Space)‖^2 ∧
        ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
          trace hT η (rightEndpoint hT.le) = (Y : Space) →
          (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
          historyForm hT hH w w ≤ historyForm hT hH η η ∧
            (historyForm hT hH η η = historyForm hT hH w w ↔ η = w) := by
  intro C M H m
  obtain ⟨hH, V, paths, hVSym, hVBound⟩ :=
    particleFlow_exists_historyEndpointOperator hO hU hX hv hρ hρ₀ hmap hflow hMom
      hinit hT hSlab hm₀ hCoercive hOld₁ hOldLe hTime hCM hCH hMBound hHBound
  have hh : 0 < h := zero_lt_one.trans_le (hOld₁.trans hOldLe)
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hCM, Real.sqrt_nonneg CH]
  have hSmall' : ‖R‖ ≤ h/(16*(C+1)) :=
    hSmall.trans (div_le_div_of_nonneg_left hh.le (by positivity)
      (by nlinarith only [hC, sq_nonneg (C+1)]))
  obtain ⟨Y, hYNorm, hYq, hYpl, hYpu⟩ :=
    exists_endpoint_activation_from_action V (M T) R p q hh hC hp hq hpq
      hVSym hVBound hShear hNeg hSmall'
  obtain ⟨ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv,
      hV, hBoundary, hNonneg, hUpper⟩ := paths Y
  have hAmplitude : V Y-M T (Y : Space) = u T := by rw [hV, add_sub_cancel_left]
  rw [hAmplitude] at hYq hYpl hYpu
  refine ⟨hH, Y, ξ, u, w, hξ₀, hξT, hξ, hu, hTang, hwTrace, hwDeriv,
    fun η hη₀ hTang => (hBoundary η hη₀ hTang).trans
      (congrArg (fun z : Space => ⟪z,trace hT η (rightEndpoint hT.le)⟫) hV),
    hYNorm, hYq, hYpl, hYpu, hNonneg, hUpper,?_⟩
  have hEnthalpy : ContDiffOn ℝ ∞ (chaplyginEnthalpy ρ) U :=
    (contDiffOn_const.sub ((hρ.inv hρ₀).pow 2)).div_const 2
  exact fun η hη₀ hηT hηTang => historyForm_minimum_of_boundary hT hH
    (fun t ht => spatialHessian_adjoint_eq hU hEnthalpy (hmap (hSlab t ht)))
    (fun ζ hζ₀ => (hCoercive ζ hζ₀).trans_eq (historyForm_self_eq_integral hT hH ζ).symm)
    m w ((hwTrace (leftEndpoint hT.le)).trans hξ₀)
    (fun t => (congrArg (fun x : Space => ⟪m t,x⟫) (hwTrace t)).trans (hTang t t.property).1)
    (V Y) hBoundary η hη₀ (hηT.trans ((hwTrace (rightEndpoint hT.le)).trans hξT).symm) hηTang

end ChaplyginBlowup.Acoustic
