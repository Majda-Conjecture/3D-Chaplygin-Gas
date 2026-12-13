import ChaplyginBlowup.RayParticleHistoryCoordinates
import ChaplyginBlowup.TimeH1TraceInjective

/-! The actual history minimizer in a common fixed transverse carrier.
Its endpoint, stationarity and amplitude all come from the same physical path. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Construct the physical history minimizer and pull it back to the fixed
initial frame. The resulting stationarity uses a common zero-endpoint
variation space, with the exact prescribed terminal coordinate. -/
theorem particleFlow_exists_fixedCarrier_history_minimizer {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (hinit : ∀ a, X (0,a) = a)
    {T C D : ℝ} (hT : 0 < T) (hC : 0 < C) (hD : 0 ≤ D)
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
    (ξT : E) :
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
      ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = F T (Q ξT) →
        (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
        Ray.historyForm hT hH (L z) (L z) ≤ Ray.historyForm hT hH η η ∧
          (Ray.historyForm hT hH η η = Ray.historyForm hT hH (L z) (L z) ↔ η = L z) := by
  intro F M H m K
  have hUnitT : IsUnit (F T) :=
    flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hSlab T ⟨hT.le,le_rfl⟩))).differentiableAt (by simp))
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit hSlab ⟨hT.le,le_rfl⟩).ne'
  have hY : ⟪m T,F T (Q ξT)⟫ = 0 :=
    (transportedPhaseCovector_pairing hUnitT m₀ (Q ξT)).trans (hQ ξT)
  obtain ⟨hH,η,u,w,hη₀,hηT,hη,hu,hTang,hwTrace,hwDeriv,hwBoundary,hwMinimum⟩ :=
    particleFlow_exists_historyH1_minimizer hO hU hX hv hρ hρ₀ hmap hflow hMom hinit
      hT hSlab hm₀ hCoercive (F T (Q ξT)) hY
  obtain ⟨L,hL⟩ := particleFlow_exists_fixedCarrier_historyMap hO hU hX hv hmap hflow hinit
    hT hC hD hSlab Q hQ H hH hInvBound hMBound hCoercive
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hz₀,hzT,hzTrace,hzDeriv,hRecover,hRecoverDeriv⟩ :=
    particleFlow_history_fixedCarrier_coordinates hO hU hX hv hmap hflow hinit
      hT hSlab Q hOnto hη₀ ξT hηT hη huc hTang
  have hEq : L z = w := by
    apply H1_eq_of_trace_eq hT
    apply ContinuousMap.ext
    intro t
    rw [(hL z).1,hwTrace]
    exact hRecover t
  refine ⟨hH,L,z,u,fun y => ⟨(hL y).1,(hL y).2.1,(hL y).2.2.1,(hL y).2.2.2.2.2⟩,
    hz₀,hzT,hu,hRecoverDeriv,?_,?_⟩
  · intro ζ hζ₀ hζT
    have hL₀ : trace hT (L ζ) (leftEndpoint hT.le) = 0 := by
      rw [(hL ζ).1,hζ₀,map_zero,map_zero]
    have hLT : trace hT (L ζ) (rightEndpoint hT.le) = 0 := by
      rw [(hL ζ).1,hζT,map_zero,map_zero]
    rw [hEq,hwBoundary (L ζ) hL₀ (hL ζ).2.2.2.1,hLT,inner_zero_right]
  · intro ψ hψ₀ hψT hψTang
    rw [hEq]
    exact hwMinimum ψ hψ₀ hψT hψTang

end ChaplyginBlowup.Acoustic
