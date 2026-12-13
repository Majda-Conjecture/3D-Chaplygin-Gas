import ChaplyginBlowup.RayParticleActivatedLabelComparison
import ChaplyginBlowup.RayParticleAmplitudeTimeDifference

/-! The actual two-label history retains its center activation and unique
minimal paths. The same amplitudes now have a time-derivative difference
and a closed-time difference trace, both linear in the label distance. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Ray
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem exists_particleFlow_activated_history_time_comparison (k : ℕ)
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
    {T : ℝ} (hT : 0 < T) {ℓ Λ : ℝ} (_hℓ : 0 ≤ ℓ) (_hΛ : 0 ≤ Λ)
    (a : Fin 2 → Space) (_ha₀ : a 0 = 0) (_ha₁ : ‖a 1‖ ≤ ℓ) {m₀ : Space}
    (_hLabel : ∀ t ∈ Icc 0 T, ∀ b ∈ Metric.closedBall (0 : Space) ℓ, (t,b) ∈ O) (_hm₀ : m₀ ≠ 0)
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
    (_hDerivative : ∀ t ∈ Icc 0 T, ∀ b ∈ Metric.closedBall (0 : Space) ℓ,
      ‖fderiv ℝ (fun x => velocityJacobian X (t,x)) b‖ ≤ Λ ∧
      ‖fderiv ℝ (fun x => velocityJacobian v (flowLift X (t,x))*velocityJacobian X (t,x)) b‖ ≤ Λ ∧
      ‖fderiv ℝ (fun x => velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,x))) b‖ ≤ Λ),
    let C := 11*(2+CM+Real.sqrt CH)
    let F (i : Fin 2) (t : ℝ) := velocityJacobian X (t,a i)
    let M (i : Fin 2) (t : ℝ) := velocityJacobian v (flowLift X (t,a i))
    let H (i : Fin 2) (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a i))
    let m (i : Fin 2) (t : ℝ) := transportedPhaseCovector X m₀ (t,a i)
    let K := 2*(1+T^2)*(Kh^k*(1+Kh^k*T))^2
    let P := 2*Kh^k*(1+T)^2+3*(Kh^k)^2*T^2
    let L₂ := Kh^k*K*P+1
    let L₁ := Kh^k*L₂+(Kh^k+9*(Kh^k)^2)*Kh^k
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
      ‖z 1-z 0‖ ≤ K*(P*(Λ*‖a 1‖)*Kh^d) ∧
      ∃ W : Fin 2 → TimeL2 T Space,
        (∀ i, (W i : ℝ → Space) =ᵐ[timeMeasure T] u i) ∧
        ‖W 1-W 0‖ ≤ (Kh^k*K*P+1)*(Λ*‖a 1‖)*Kh^d ∧
        ∃ w : H1 (E := Space) T,
          (w : Graph T Space).fst = W 1-W 0 ∧
          ((w : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
            (fun t => amplitudeRhs (M 1 t) (m 1 t) (u 1 t)-
              amplitudeRhs (M 0 t) (m 0 t) (u 0 t)) ∧
          (∀ t : Icc (0:ℝ) T, trace hT w t = u 1 t-u 0 t) ∧
          ‖(w : Graph T Space).snd‖ ≤ L₁*(Λ*‖a 1‖)*Kh^d ∧
          ‖trace hT w‖ ≤ (L₂/Real.sqrt T+Real.sqrt T*L₁)*(Λ*‖a 1‖)*Kh^d := by
  obtain ⟨d,hd⟩ := exists_particleFlow_activated_history_label_comparison (E := E) k CM CH hCM hCH
  refine ⟨d,?_⟩
  intro O U hO hU X v ρ hX hv hρ hρ₀ hmap hflow hMom hinit T hT ℓ Λ hℓ hΛ a ha₀ ha₁ m₀
    hLabel hm₀ hCoercive h hOld hOld₁ hOldLe hTime hMBound hHBound p q hp hq hpq R hShear hNeg hSmall
    Q hQ hOnto Kh hKh hT₁ hTimeFinite hInvFinite hMFinite hCoefficients hDerivative C F M H m K P L₂ L₁
  obtain ⟨Y,hH,L,z,u,hL,hEnds,hu,hUD,hMin,hY,hqT,hpLo,hpHi,hz,hzD,hzDiff,W,hW,hWDiff⟩ :=
    hd hO hU hX hv hρ hρ₀ hmap hflow hMom hinit hT hℓ hΛ a ha₀ ha₁ hLabel hm₀
      hCoercive hOld₁ hOldLe hTime hMBound hHBound p q hp hq hpq R hShear hNeg hSmall
      Q hQ hOnto Kh hKh hT₁ hTimeFinite hInvFinite hMFinite hCoefficients hDerivative
  have hMem (i : Fin 2) : a i ∈ Metric.closedBall (0 : Space) ℓ := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with hi | hi
    · rw [hi,ha₀]
      exact Metric.mem_closedBall_self hℓ
    · rw [hi]
      simpa only [Metric.mem_closedBall,dist_zero_right] using ha₁
  have hSlab (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : (t,a i) ∈ O :=
    hLabel t ht (a i) (hMem i)
  have hVariation (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖F 1 t-F 0 t‖ ≤ Λ*‖a 1‖ ∧
      ‖M 1 t*F 1 t-M 0 t*F 0 t‖ ≤ Λ*‖a 1‖ ∧ ‖H 1 t-H 0 t‖ ≤ Λ*‖a 1‖ := by
    have he := particleFlow_history_coefficients_label_difference hO hU hX hv hρ hρ₀ hmap
      hℓ (hLabel t ht) ha₁ (hDerivative t ht)
    simpa only [F,M,H,ha₀] using he
  have hB : 0 ≤ Kh^k := pow_nonneg (zero_le_two.trans hKh) k
  have hδ : 0 ≤ Λ*‖a 1‖ := mul_nonneg hΛ (norm_nonneg _)
  have hW₀ : ‖W 0‖ ≤ Kh^k*Kh^d := by
    have h : ‖W 0‖ ≤ Kh^k*‖(z 0 : Graph T E).snd‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [hW 0,hUD 0,
        ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t hw hu' ht
      rw [hw,← hu']
      exact ((F 0 t).le_of_opNorm_le (hCoefficients 0 t (Ioc_subset_Icc_self ht)).1 _).trans_eq
        (congrArg (fun s : ℝ => Kh^k*s) (Q.norm_map _))
    exact h.trans (mul_le_mul_of_nonneg_left hzD hB)
  obtain ⟨w,hVal,hDer,hTrace,hNorm,hSup⟩ := particleFlow_amplitude_time_difference
    hO hU hX hv hmap hflow hinit hT hB hδ a hm₀ hSlab hInvFinite hMFinite
    (fun t ht => ⟨(hVariation t ht).1,(hVariation t ht).2.1⟩) u hu W hW
  have hCoeff : 0 ≤ (Kh^k+9*(Kh^k)^2)*(Λ*‖a 1‖) := by positivity
  have hBudget : Kh^k*‖W 1-W 0‖+(Kh^k+9*(Kh^k)^2)*(Λ*‖a 1‖)*‖W 0‖ ≤
      L₁*(Λ*‖a 1‖)*Kh^d := by
    calc
      _ ≤ Kh^k*(L₂*(Λ*‖a 1‖)*Kh^d)+
          (Kh^k+9*(Kh^k)^2)*(Λ*‖a 1‖)*(Kh^k*Kh^d) :=
        add_le_add (mul_le_mul_of_nonneg_left hWDiff hB)
          (mul_le_mul_of_nonneg_left hW₀ hCoeff)
      _ = _ := by dsimp only [L₁]; ring
  refine ⟨Y,hH,L,z,u,hL,hEnds,hu,hUD,hMin,hY,hqT,hpLo,hpHi,hz,hzD,hzDiff,W,hW,hWDiff,
    w,hVal,hDer,hTrace,hNorm.trans hBudget,?_⟩
  refine hSup.trans ?_
  calc
    _ ≤ (L₂*(Λ*‖a 1‖)*Kh^d)/Real.sqrt T+Real.sqrt T*(L₁*(Λ*‖a 1‖)*Kh^d) :=
      add_le_add (div_le_div_of_nonneg_right hWDiff (Real.sqrt_nonneg T))
        (mul_le_mul_of_nonneg_left hBudget (Real.sqrt_nonneg T))
    _ = _ := by ring

end ChaplyginBlowup.Acoustic
