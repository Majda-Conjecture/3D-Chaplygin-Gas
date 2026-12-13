import ChaplyginBlowup.RayParticleActivatedHistoryCoordinates
import ChaplyginBlowup.RayParticleHistoryTwoLabels

/-! The actual two-label producer preserves the central activation and
consumes its fixed-coordinate bound through physical uniqueness. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Ray
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem exists_particleFlow_activated_twoLabel_history_power (k : ℕ)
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
    {T : ℝ} (hT : 0 < T) (a : Fin 2 → Space) {m₀ : Space}
    (_hSlab : ∀ i t, t ∈ Icc 0 T → (t, a i) ∈ O) (_hm₀ : m₀ ≠ 0)
    (_hCoercive : ∀ i, ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ) * ‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2 -
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a i))
              (traceExtension hT.le (trace hT w) t), traceExtension hT.le (trace hT w) t⟫)
    {h hOld : ℝ} (_hOld₁ : 1 ≤ hOld) (_hOldLe : hOld ≤ h)
    (_hTime : T⁻¹ ≤ h)
    (_hMBound : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t, a 0))‖ ≤ CM*h)
    (_hHBound : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t, a 0))‖ ≤ CH*h*hOld)
    (p q : transversePlane (transportedPhaseCovector X m₀ (T, a 0)))
    (_hp : ‖(p : Space)‖ = 1) (_hq : ‖(q : Space)‖ = 1)
    (_hpq : ⟪(p : Space), (q : Space)⟫ = 0)
    (R : Space →L[ℝ] Space)
    (_hShear : ∀ z : Space, velocityJacobian v (flowLift X (T, a 0)) z =
      (h*⟪(p : Space), z⟫) • (q : Space)+R z)
    (_hNeg : ⟪R (p : Space), (p : Space)⟫ < 0)
    (_hSmall : ‖R‖ ≤ h/(32*(11*(2+CM+Real.sqrt CH)+1)^2))
    (Q : E →ₗᵢ[ℝ] Space) (_hQ : ∀ x : E, ⟪m₀,Q x⟫ = 0)
    (_hOnto : ∀ y : Space, ⟪m₀,y⟫ = 0 → ∃ x : E, Q x = y)
    (Kh : ℝ) (_hKh : 2 ≤ Kh) (_hT₁ : T ≤ 1) (_hTimeFinite : T⁻¹ ≤ Kh^k)
    (_hInvFinite : ∀ i t, t ∈ Icc 0 T → ‖inverseFlowJacobian X (t,a i)‖ ≤ Kh^k)
    (_hMFinite : ∀ i t, t ∈ Icc 0 T → ‖velocityJacobian v (flowLift X (t,a i))‖ ≤ Kh^k)
    (_hCoefficients : ∀ i t, t ∈ Icc 0 T →
      ‖velocityJacobian X (t,a i)‖ ≤ Kh^k ∧
      ‖velocityJacobian v (flowLift X (t,a i))*velocityJacobian X (t,a i)‖ ≤ Kh^k ∧
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a i))‖ ≤ Kh^k)
    (δ : ℝ) (_hδ : 0 ≤ δ)
    (_hVariation : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian X (t,a 1)-velocityJacobian X (t,a 0)‖ ≤ δ ∧
      ‖velocityJacobian v (flowLift X (t,a 1))*velocityJacobian X (t,a 1)-
        velocityJacobian v (flowLift X (t,a 0))*velocityJacobian X (t,a 0)‖ ≤ δ ∧
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a 1))-
        velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a 0))‖ ≤ δ),
    let C := 11*(2+CM+Real.sqrt CH)
    let F (i : Fin 2) (t : ℝ) := velocityJacobian X (t,a i)
    let M (i : Fin 2) (t : ℝ) := velocityJacobian v (flowLift X (t,a i))
    let H (i : Fin 2) (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a i))
    let m (i : Fin 2) (t : ℝ) := transportedPhaseCovector X m₀ (t,a i)
    let K := 2*(1+T^2)*(Kh^k*(1+Kh^k*T))^2
    let P := 2*Kh^k*(1+T)^2+3*(Kh^k)^2*T^2
    ∃ Y : transversePlane (m 0 T),
    let ξT := Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (T,a 0) (Y : Space))
    ∃ hH : ∀ i, ContinuousOn (H i) (Icc 0 T),
    ∃ (L : Fin 2 → H1 (E := E) T →L[ℝ] H1 (E := Space) T)
      (z : Fin 2 → H1 (E := E) T) (u : Fin 2 → ℝ → Space),
      (∀ i y, ∀ t : Icc (0:ℝ) T, trace hT (L i y) t = F i t (Q (trace hT y t))) ∧
      (∀ i, trace hT (z i) (leftEndpoint hT.le) = 0 ∧ trace hT (z i) (rightEndpoint hT.le) = ξT) ∧
      (∀ i t, t ∈ Icc 0 T → HasDerivAt (u i) (amplitudeRhs (M i t) (m i t) (u i t)) t) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, F i t (Q ((z i : Graph T E).snd t)) = u i t) ∧
      (∀ i, ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = F i T (Q ξT) →
        (∀ t : Icc (0:ℝ) T, ⟪m i t,trace hT η t⟫ = 0) →
        historyForm hT (hH i) (L i (z i)) (L i (z i)) ≤ historyForm hT (hH i) η η ∧
          (historyForm hT (hH i) η η = historyForm hT (hH i) (L i (z i)) (L i (z i)) ↔ η = L i (z i))) ∧
      ‖(Y : Space)‖ ≤ (8*(C+1)*(4*C*(C+1)+1))/h ∧
      ⟪u 0 T,(q : Space)⟫ = 1 ∧
      -(8*(C+1)^2) ≤ ⟪u 0 T,(p : Space)⟫ ∧ ⟪u 0 T,(p : Space)⟫ ≤ 0 ∧
      ‖z 0‖ ≤ Kh^d ∧ ‖(z 0 : Graph T E).snd‖ ≤ Kh^d ∧
      ‖z 1-z 0‖ ≤ K*(P*δ*Kh^d) ∧
      ∃ W : Fin 2 → TimeL2 T Space,
        (∀ i, (W i : ℝ → Space) =ᵐ[timeMeasure T] u i) ∧
        ‖W 1-W 0‖ ≤ (Kh^k*K*P+1)*δ*Kh^d := by
  obtain ⟨d,hd⟩ := exists_particleFlow_activated_history_coordinates_power (E := E) k CM CH hCM hCH
  refine ⟨d,?_⟩
  intro O U hO hU X v ρ hX hv hρ hρ₀ hmap hflow hMom hinit T hT a m₀ hSlab hm₀
    hCoercive h hOld hOld₁ hOldLe hTime hMBound hHBound p q hp hq hpq R hShear hNeg hSmall
    Q hQ hOnto Kh hKh hT₁ hTimeFinite hInvFinite hMFinite hCoefficients δ hδ hVariation C F M H m K P
  obtain ⟨hH₀,Y,ξ,u₀,w,z₀,hξ₀,hξT,hξ,hu₀,hTang,hwTrace,hwDeriv,hBoundary,
      hYNorm,hYq,hYpl,hYpu,hNonneg,hUpper,hz₀Left,hz₀Right,hRecover,hRecoverDeriv,hz₀Norm,hz₀D,hMin₀⟩ :=
    hd hO hU hX hv hρ hρ₀ hmap hflow hMom hinit hT (hSlab 0) hm₀ (hCoercive 0)
      hOld₁ hOldLe hTime hMBound hHBound p q hp hq hpq R hShear hNeg hSmall
      Q hQ hOnto Kh hKh hT₁ hTimeFinite (hInvFinite 0) (hMFinite 0) (hCoefficients 0)
  let ξT := Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (T,a 0) (Y : Space))
  obtain ⟨hH,L,z,u,hL,hzEnds,hu,hUD,hMin,hDifference,W,hW,hAmplitude⟩ :=
    particleFlow_exists_twoLabel_history_comparison hO hU hX hv hρ hρ₀ hmap hflow hMom hinit
      (C := Kh^k) (D := Kh^k) (B := Kh^k) hT
      (pow_pos (zero_lt_two.trans_le hKh) k) (by positivity) (by positivity) hδ a hm₀ hSlab
      Q hQ hOnto hInvFinite hMFinite hCoercive ξT hCoefficients hVariation
  have hUnit (t : ℝ) (ht : t ∈ Icc 0 T) : IsUnit (F 0 t) :=
    flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hSlab 0 t ht))).differentiableAt (by simp))
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit (hSlab 0) ht).ne'
  have hTerminal : F 0 T (Q ξT) = (Y : Space) :=
    (particleFlow_terminal_coordinate Q hOnto (hUnit T ⟨hT.le,le_rfl⟩) Y.property).1
  have hLeft : trace hT (L 0 (z 0)) (leftEndpoint hT.le) = 0 := by
    rw [hL, (hzEnds 0).1, map_zero, map_zero]
  have hRight : trace hT (L 0 (z 0)) (rightEndpoint hT.le) = (Y : Space) :=
    (hL 0 (z 0) (rightEndpoint hT.le)).trans
      ((congrArg (fun x : E => F 0 T (Q x)) (hzEnds 0).2).trans hTerminal)
  have hLzTang (t : Icc (0:ℝ) T) : ⟪m 0 t,trace hT (L 0 (z 0)) t⟫ = 0 := by
    rw [hL]
    exact (transportedPhaseCovector_pairing (hUnit t t.property) m₀ (Q (trace hT (z 0) t))).trans
      (hQ (trace hT (z 0) t))
  have hPhysicalEq : L 0 (z 0) = w := historyForm_minimizer_eq hT hH₀ (m 0) Y w (L 0 (z 0))
    ((hwTrace (leftEndpoint hT.le)).trans hξ₀) hLeft
    ((hwTrace (rightEndpoint hT.le)).trans hξT) hRight
    (fun t => (congrArg (fun x : Space => ⟪m 0 t,x⟫) (hwTrace t)).trans (hTang t t.property).1)
    hLzTang hMin₀ (fun η hη₀ hηT hηTang => (hMin 0 η hη₀ (hηT.trans hTerminal.symm) hηTang).1)
  have hzEq : z 0 = z₀ := history_coordinates_eq_of_forward_trace hT (F 0) hUnit Q (z 0) z₀
    (fun t => (hL 0 (z 0) t).symm.trans
      ((congrArg (fun y : H1 (E := Space) T => trace hT y t) hPhysicalEq).trans
        ((hwTrace t).trans (hRecover t).symm)))
  have hUae : u 0 =ᵐ[timeMeasure T] u₀ := by
    filter_upwards [hUD 0,hRecoverDeriv] with t ht hs
    rw [hzEq] at ht
    exact ht.symm.trans hs
  have hUeq : EqOn (u 0) u₀ (Icc 0 T) := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne
    (by rw [← restrict_Ioc_eq_restrict_Icc]; exact hUae)
    (fun t ht => (hu 0 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu₀ t ht).continuousAt.continuousWithinAt)
  have hNorm : ‖z 0‖ ≤ Kh^d ∧ ‖(z 0 : Graph T E).snd‖ ≤ Kh^d :=
    ⟨(congrArg norm hzEq).trans_le hz₀Norm,
      (congrArg (fun y : H1 (E := E) T => ‖(y : Graph T E).snd‖) hzEq).trans_le hz₀D⟩
  have hKP : 0 ≤ K ∧ 0 ≤ P := by dsimp only [K,P]; constructor <;> positivity
  refine ⟨Y,hH,L,z,u,hL,hzEnds,hu,hUD,hMin,hYNorm,
    by simpa only [hUeq ⟨hT.le,le_rfl⟩] using hYq,
    by simpa only [hUeq ⟨hT.le,le_rfl⟩] using hYpl,
    by simpa only [hUeq ⟨hT.le,le_rfl⟩] using hYpu,
    hNorm.1,hNorm.2,?_,W,hW,?_⟩
  · exact hDifference.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hNorm.2 (mul_nonneg hKP.2 hδ)) hKP.1)
  · exact hAmplitude.trans (mul_le_mul_of_nonneg_left hNorm.2
      (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (zero_le_two.trans hKh) k) hKP.1) hKP.2) zero_le_one) hδ))

end ChaplyginBlowup.Acoustic
