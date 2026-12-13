import ChaplyginBlowup.RayParticleHistoryReferenceBound
import ChaplyginBlowup.RayHistoryReferencePower

/-! A fixed power controls the actual fixed-carrier history minimizer.
The terminal coordinate is explicit: its activated value is a subsequent input. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Preserve the actual amplitude equation, endpoint values and unique
physical minimality while bounding the coordinate graph by a fixed power. -/
theorem particleFlow_exists_fixedCarrier_history_minimizer_with_power_bound {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (hinit : ∀ a, X (0,a) = a)
    {T C D B : ℝ} (hT : 0 < T) (hC : 0 < C) (hD : 0 ≤ D) (hB : 0 ≤ B)
    {a m₀ : Space} (hm₀ : m₀ ≠ 0) (hSlab : ∀ t ∈ Icc 0 T, (t,a) ∈ O)
    (Q : E →ₗᵢ[ℝ] Space) (hQ : ∀ z, ⟪m₀,Q z⟫ = 0)
    (hOnto : ∀ z : Space, ⟪m₀,z⟫ = 0 → ∃ y : E, Q y = z)
    (hInvBound : ∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ C)
    (hMBound : ∀ t ∈ Icc 0 T, ‖velocityJacobian v (flowLift X (t,a))‖ ≤ D)
    (hCoercive : ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2-
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a))
            (traceExtension hT.le (trace hT w) t),traceExtension hT.le (trace hT w) t⟫)
    (hBounds : ∀ t ∈ Icc 0 T,
      ‖velocityJacobian X (t,a)‖ ≤ B ∧
      ‖velocityJacobian v (flowLift X (t,a))*velocityJacobian X (t,a)‖ ≤ B ∧
      ‖velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a))‖ ≤ B)
    (ξT : E) (k : ℕ) (Kh : ℝ) (hKh : 2 ≤ Kh) (hT₁ : T ≤ 1)
    (hCFinite : C ≤ Kh^k) (hDFinite : D ≤ Kh^k) (hBFinite : B ≤ Kh^k)
    (hEndFinite : ‖ξT‖ ≤ Kh^k) (hTimeFinite : T⁻¹ ≤ Kh^k) :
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
      (∀ t ∈ Icc 0 T, HasDerivAt u (Ray.amplitudeRhs (M t) (m t) (u t)) t) ∧
      (∀ᵐ t ∂timeMeasure T, F t (Q ((z : Graph T E).snd t)) = u t) ∧
      (∀ ζ : H1 (E := E) T, trace hT ζ (leftEndpoint hT.le) = 0 →
        trace hT ζ (rightEndpoint hT.le) = 0 → Ray.historyForm hT hH (L z) (L ζ) = 0) ∧
      ‖z‖ ≤ Kh^(9*k+7) ∧ ‖(z : Graph T E).snd‖ ≤ Kh^(9*k+7) ∧
      ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = F T (Q ξT) →
        (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
        Ray.historyForm hT hH (L z) (L z) ≤ Ray.historyForm hT hH η η ∧
          (Ray.historyForm hT hH η η = Ray.historyForm hT hH (L z) (L z) ↔ η = L z) := by
  intro F M H m K
  obtain ⟨hH,L,z,u,hL,hz₀,hzT,hu,hUD,hStation,hBound,hMin⟩ :=
    particleFlow_exists_fixedCarrier_history_minimizer_with_reference_bound hO hU hX hv hρ hρ₀
      hmap hflow hMom hinit hT hC hD hB hm₀ hSlab Q hQ hOnto hInvBound hMBound
      hCoercive hBounds ξT
  have hz : ‖z‖ ≤ Kh^(9*k+7) := hBound.trans
    (Ray.history_reference_coefficient_le_power k hKh hT hT₁ hC.le hD hB (norm_nonneg ξT)
      hCFinite hDFinite hBFinite hEndFinite hTimeFinite)
  exact ⟨hH,L,z,u,hL,hz₀,hzT,hu,hUD,hStation,hz,
    (WithLp.norm_snd_le _ (z : Graph T E)).trans hz,hMin⟩

end ChaplyginBlowup.Acoustic
