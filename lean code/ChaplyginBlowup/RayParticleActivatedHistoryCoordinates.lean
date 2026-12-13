import ChaplyginBlowup.RayParticleActivationBoundary
import ChaplyginBlowup.RayParticleHistoryPhysicalEndpoint
import ChaplyginBlowup.RayHistoryMinimizerIdentification

/-! The normalized center activation and the polynomial reference bound
hold for the same actual physical history and its fixed coordinates. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Ray
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem exists_particleFlow_activated_history_coordinates_power (k : ℕ)
    (CM CH : ℝ) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) :
    ∃ d : ℕ, ∀ {O U : Set SpaceTime}
    (_hO : IsOpen O) (_hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (_hX : ContDiffOn ℝ ∞ X O) (_hv : ContDiffOn ℝ ∞ v U)
    (_hρ : ContDiffOn ℝ ∞ ρ U) (_hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (_hmap : MapsTo (flowLift X) O U)
    (_hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (_hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (_hinit : ∀ a, X (0, a) = a)
    {T : ℝ} (hT : 0 < T) {a m₀ : Space}
    (_hSlab : ∀ t ∈ Icc 0 T, (t, a) ∈ O) (_hm₀ : m₀ ≠ 0)
    (_hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ) * ‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2 -
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
              (traceExtension hT.le (trace hT w) t), traceExtension hT.le (trace hT w) t⟫)
    {h hOld : ℝ} (_hOld₁ : 1 ≤ hOld) (_hOldLe : hOld ≤ h)
    (_hTime : T⁻¹ ≤ h)
    (_hMBound : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t, a))‖ ≤ CM*h)
    (_hHBound : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))‖ ≤ CH*h*hOld)
    (p q : transversePlane (transportedPhaseCovector X m₀ (T, a)))
    (_hp : ‖(p : Space)‖ = 1) (_hq : ‖(q : Space)‖ = 1)
    (_hpq : ⟪(p : Space), (q : Space)⟫ = 0)
    (R : Space →L[ℝ] Space)
    (_hShear : ∀ z : Space, velocityJacobian v (flowLift X (T, a)) z =
      (h*⟪(p : Space), z⟫) • (q : Space)+R z)
    (_hNeg : ⟪R (p : Space), (p : Space)⟫ < 0)
    (_hSmall : ‖R‖ ≤ h/(32*(11*(2+CM+Real.sqrt CH)+1)^2))
    (Q : E →ₗᵢ[ℝ] Space) (_hQ : ∀ x : E, ⟪m₀,Q x⟫ = 0)
    (_hOnto : ∀ y : Space, ⟪m₀,y⟫ = 0 → ∃ x : E, Q x = y)
    (Kh : ℝ) (_hKh : 2 ≤ Kh) (_hT₁ : T ≤ 1) (_hTimeFinite : T⁻¹ ≤ Kh^k)
    (_hInvFinite : ∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ Kh^k)
    (_hMFinite : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t,a))‖ ≤ Kh^k)
    (_hCoefficients : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian X (t,a)‖ ≤ Kh^k ∧
      ‖velocityJacobian v (flowLift X (t,a))*velocityJacobian X (t,a)‖ ≤ Kh^k ∧
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a))‖ ≤ Kh^k),
    let C := 11*(2+CM+Real.sqrt CH)
    let M (t : ℝ) := velocityJacobian v (flowLift X (t, a))
    let H (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t, a)
    ∃ hH : ContinuousOn H (Icc 0 T), ∃ Y : transversePlane (m T),
      ∃ ξ u : ℝ → Space, ∃ w : H1 (E := Space) T, ∃ z : H1 (E := E) T,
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
        trace hT z (leftEndpoint hT.le) = 0 ∧
        trace hT z (rightEndpoint hT.le) =
          Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (T,a) (Y : Space)) ∧
        (∀ t : Icc (0:ℝ) T, velocityJacobian X (t,a) (Q (trace hT z t)) = ξ t) ∧
        (∀ᵐ t ∂timeMeasure T, velocityJacobian X (t,a) (Q ((z : Graph T E).snd t)) = u t) ∧
        ‖z‖ ≤ Kh^d ∧ ‖(z : Graph T E).snd‖ ≤ Kh^d ∧
        ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
          trace hT η (rightEndpoint hT.le) = (Y : Space) →
          (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
          historyForm hT hH w w ≤ historyForm hT hH η η ∧
            (historyForm hT hH η η = historyForm hT hH w w ↔ η = w) := by
  let C₀ := 11*(2+CM+Real.sqrt CH)
  have hA : 0 ≤ 8*(C₀+1)*(4*C₀*(C₀+1)+1) := by dsimp only [C₀]; positivity
  obtain ⟨d,hd⟩ := exists_particleFlow_history_power_of_physical_endpoint
    (E := E) k (8*(C₀+1)*(4*C₀*(C₀+1)+1)) hA
  refine ⟨d,?_⟩
  intro O U hO hU X v ρ hX hv hρ hρ₀ hmap hflow hMom hinit T hT a m₀ hSlab hm₀
    hCoercive h hOld hOld₁ hOldLe hTime hMBound hHBound p q hp hq hpq R hShear hNeg hSmall
    Q hQ hOnto Kh hKh hT₁ hTimeFinite hInvFinite hMFinite hCoefficients C M H m
  obtain ⟨hH,Y,ξ,u,w,hξ₀,hξT,hξ,hu,hTang,hwTrace,hwDeriv,hBoundary,
      hYNorm,hYq,hYpl,hYpu,hNonneg,hUpper,hMin⟩ :=
    particleFlow_exists_history_activation_with_minimum hO hU hX hv hρ hρ₀ hmap hflow
      hMom hinit hT hSlab hm₀ hCoercive hOld₁ hOldLe hTime hCM hCH hMBound hHBound
      p q hp hq hpq R hShear hNeg hSmall
  have hUnit (t : ℝ) (ht : t ∈ Icc 0 T) : IsUnit (velocityJacobian X (t,a)) :=
    flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hSlab t ht))).differentiableAt (by simp))
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit hSlab ht).ne'
  obtain ⟨hH',L,zR,uR,hL,hzR₀,hzRT,hLzRT,huR,hUDR,hStation,hzR,hzRD,hMinR⟩ :=
    hd hO hU hX hv hρ hρ₀ hmap hflow hMom hinit (C := Kh^k) (D := Kh^k) (B := Kh^k)
      hT (pow_pos (zero_lt_two.trans_le hKh) k) (by positivity) (by positivity)
      hm₀ hSlab Q hQ hOnto hInvFinite hMFinite hCoercive hCoefficients
      Y Y.property h (hOld₁.trans hOldLe) hYNorm Kh hKh hT₁ le_rfl le_rfl le_rfl hTimeFinite
  have hLzR₀ : trace hT (L zR) (leftEndpoint hT.le) = 0 := by
    rw [(hL zR).1, hzR₀, map_zero, map_zero]
  have hLzRTang (t : Icc (0:ℝ) T) : ⟪m t,trace hT (L zR) t⟫ = 0 := by
    rw [(hL zR).1]
    exact (transportedPhaseCovector_pairing (hUnit t t.property) m₀ (Q (trace hT zR t))).trans
      (hQ (trace hT zR t))
  have hPhysicalEq : L zR = w := historyForm_minimizer_eq hT hH m Y w (L zR)
    ((hwTrace (leftEndpoint hT.le)).trans hξ₀) hLzR₀
    ((hwTrace (rightEndpoint hT.le)).trans hξT) hLzRT
    (fun t => (congrArg (fun x : Space => ⟪m t,x⟫) (hwTrace t)).trans (hTang t t.property).1)
    hLzRTang hMin (fun η hη₀ hηT hηTang => (hMinR η hη₀ hηT hηTang).1)
  obtain ⟨z,hz₀,hzT,hzTrace,hzDeriv,hRecover,hRecoverDeriv⟩ :=
    particleFlow_history_fixedCarrier_coordinates hO hU hX hv hmap hflow hinit hT hSlab Q hOnto
      hξ₀ (Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (T,a) Y))
      (hξT.trans (particleFlow_terminal_coordinate Q hOnto (hUnit T ⟨hT.le,le_rfl⟩) Y.property).1.symm)
      hξ (fun t ht => (hu t ht).continuousAt.continuousWithinAt) hTang
  have hForwardR (t : Icc (0:ℝ) T) : velocityJacobian X (t,a) (Q (trace hT zR t)) = ξ t :=
    ((hL zR).1 t).symm.trans
      ((congrArg (fun y : H1 (E := Space) T => trace hT y t) hPhysicalEq).trans (hwTrace t))
  have hzEq : z = zR := history_coordinates_eq_of_forward_trace hT
    (fun t => velocityJacobian X (t,a)) hUnit Q z zR
    (fun t => (hRecover t).trans (hForwardR t).symm)
  exact ⟨hH,Y,ξ,u,w,z,hξ₀,hξT,hξ,hu,hTang,hwTrace,hwDeriv,hBoundary,
    hYNorm,hYq,hYpl,hYpu,hNonneg,hUpper,hz₀,hzT,hRecover,hRecoverDeriv,
    (congrArg norm hzEq).trans_le hzR,
    (congrArg (fun y : H1 (E := E) T => ‖(y : Graph T E).snd‖) hzEq).trans_le hzRD,hMin⟩

end ChaplyginBlowup.Acoustic
