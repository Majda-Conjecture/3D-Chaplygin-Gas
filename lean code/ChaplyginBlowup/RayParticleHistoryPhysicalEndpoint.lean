import ChaplyginBlowup.RayParticleHistoryReferencePower
import ChaplyginBlowup.RayParticleTerminalCoordinate

/-! The physical terminal estimate supplies the actual coordinate budget
for the same history minimizer. The exponent is fixed before current data. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Use the inverse-flow pullback of the chosen physical endpoint. The
terminal estimate A/h has the form produced by the center activation. -/
theorem exists_particleFlow_history_power_of_physical_endpoint (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ d : ℕ, ∀ {O U : Set SpaceTime}
    (_hO : IsOpen O) (_hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (_hX : ContDiffOn ℝ ∞ X O) (_hv : ContDiffOn ℝ ∞ v U)
    (_hρ : ContDiffOn ℝ ∞ ρ U) (_hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (_hmap : MapsTo (flowLift X) O U)
    (_hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (_hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (_hinit : ∀ a, X (0,a) = a)
    {T C D B : ℝ} (hT : 0 < T) (_hC : 0 < C) (_hD : 0 ≤ D) (_hB : 0 ≤ B)
    {a m₀ : Space} (_hm₀ : m₀ ≠ 0) (_hSlab : ∀ t ∈ Icc 0 T, (t,a) ∈ O)
    (Q : E →ₗᵢ[ℝ] Space) (_hQ : ∀ z, ⟪m₀,Q z⟫ = 0)
    (_hOnto : ∀ z : Space, ⟪m₀,z⟫ = 0 → ∃ y : E, Q y = z)
    (_hInvBound : ∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ C)
    (_hMBound : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t,a))‖ ≤ D)
    (_hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2-
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a))
            (traceExtension hT.le (trace hT w) t),traceExtension hT.le (trace hT w) t⟫)
    (_hBounds : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian X (t,a)‖ ≤ B ∧
      ‖velocityJacobian v (flowLift X (t,a))*velocityJacobian X (t,a)‖ ≤ B ∧
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a))‖ ≤ B)
    (Y : Space) (_hY : ⟪transportedPhaseCovector X m₀ (T,a),Y⟫ = 0)
    (h : ℝ) (_hh : 1 ≤ h) (_hEnd : ‖Y‖ ≤ A/h)
    (Kh : ℝ) (_hKh : 2 ≤ Kh) (_hT₁ : T ≤ 1)
    (_hCFinite : C ≤ Kh^k) (_hDFinite : D ≤ Kh^k) (_hBFinite : B ≤ Kh^k)
    (_hTimeFinite : T⁻¹ ≤ Kh^k),
    let ξT := Q.toContinuousLinearMap.adjoint (inverseFlowJacobian X (T,a) Y)
    let F (t : ℝ) := velocityJacobian X (t,a)
    let M (t : ℝ) := velocityJacobian v (flowLift X (t,a))
    let H (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
    let K := 2*(1+T^2)*(C*(1+D*T))^2
    ∃ hH : ContinuousOn H (Icc 0 T),
    ∃ (L : H1 (E := E) T →L[ℝ] H1 (E := Space) T) (z : H1 (E := E) T) (u : ℝ → Space),
      (∀ y : H1 (E := E) T,
        (∀ t : Icc (0:ℝ) T, trace hT (L y) t = F t (Q (trace hT y t))) ∧
        (((L y : Graph T Space).fst : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => F t (Q ((y : Graph T E).fst t))) ∧
        (((L y : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
          fun t => M t (F t (Q ((y : Graph T E).fst t)))+F t (Q ((y : Graph T E).snd t))) ∧
        (trace hT y (leftEndpoint hT.le) = 0 → K⁻¹*‖y‖^2 ≤ Ray.historyForm hT hH (L y) (L y))) ∧
      trace hT z (leftEndpoint hT.le) = 0 ∧ trace hT z (rightEndpoint hT.le) = ξT ∧
      trace hT (L z) (rightEndpoint hT.le) = Y ∧
      (∀ t ∈ Icc 0 T, HasDerivAt u (Ray.amplitudeRhs (M t) (m t) (u t)) t) ∧
      (∀ᵐ t ∂timeMeasure T, F t (Q ((z : Graph T E).snd t)) = u t) ∧
      (∀ ζ : H1 (E := E) T, trace hT ζ (leftEndpoint hT.le) = 0 →
        trace hT ζ (rightEndpoint hT.le) = 0 → Ray.historyForm hT hH (L z) (L ζ) = 0) ∧
      ‖z‖ ≤ Kh^d ∧ ‖(z : Graph T E).snd‖ ≤ Kh^d ∧
      ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = Y →
        (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
        Ray.historyForm hT hH (L z) (L z) ≤ Ray.historyForm hT hH η η ∧
          (Ray.historyForm hT hH η η = Ray.historyForm hT hH (L z) (L z) ↔ η = L z) := by
  obtain ⟨e,he⟩ := exists_particleFlow_terminal_coordinate_power (E := E) k A hA
  refine ⟨9*(max k e)+7,?_⟩
  intro O U hO hU X v ρ hX hv hρ hρ₀ hmap hflow hMom hinit T C D B hT hC hD hB
    a m₀ hm₀ hSlab Q hQ hOnto hInvBound hMBound hCoercive hBounds
    Y hY h hh hEnd Kh hKh hT₁ hCFinite hDFinite hBFinite hTimeFinite ξT F M H m K
  have hUnit : IsUnit (velocityJacobian X (T,a)) :=
    flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hSlab T ⟨hT.le,le_rfl⟩))).differentiableAt (by simp))
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit hSlab ⟨hT.le,le_rfl⟩).ne'
  have hScale : Kh^k ≤ Kh^(max k e) :=
    pow_le_pow_right₀ (one_le_two.trans hKh) (le_max_left k e)
  have hEndFinite : ‖ξT‖ ≤ Kh^(max k e) :=
    (he Q hOnto hUnit hY hKh hh ((hInvBound T ⟨hT.le,le_rfl⟩).trans hCFinite) hEnd).trans
      (pow_le_pow_right₀ (one_le_two.trans hKh) (le_max_right k e))
  obtain ⟨hH,L,z,u,hL,hz₀,hzT,hu,hUD,hStation,hz,hzD,hMin⟩ :=
    particleFlow_exists_fixedCarrier_history_minimizer_with_power_bound hO hU hX hv hρ hρ₀
      hmap hflow hMom hinit hT hC hD hB hm₀ hSlab Q hQ hOnto hInvBound hMBound hCoercive
      hBounds ξT (max k e) Kh hKh hT₁ (hCFinite.trans hScale) (hDFinite.trans hScale)
      (hBFinite.trans hScale) hEndFinite (hTimeFinite.trans hScale)
  exact ⟨hH,L,z,u,hL,hz₀,hzT,
    ((hL z).1 (rightEndpoint hT.le)).trans
      ((congrArg (fun w : E => F T (Q w)) hzT).trans
        (particleFlow_terminal_coordinate Q hOnto hUnit hY).1),hu,hUD,hStation,hz,hzD,
    fun η hη₀ hηT hTang => hMin η hη₀
      (hηT.trans (particleFlow_terminal_coordinate Q hOnto hUnit hY).1.symm) hTang⟩

end ChaplyginBlowup.Acoustic
