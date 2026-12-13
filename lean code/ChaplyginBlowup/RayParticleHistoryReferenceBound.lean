import ChaplyginBlowup.RayParticleFixedCarrierMinimum
import ChaplyginBlowup.RayHistoryFixedCarrierReference

/-! Bound the actual physical history minimizer through the affine lift
of its fixed terminal coordinate, without an exponential history loss. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The same constructed physical minimizer has a polynomial reference
bound. All coefficients are read from the actual initialized flow. -/
theorem particleFlow_exists_fixedCarrier_history_minimizer_with_reference_bound {O U : Set SpaceTime}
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
      ‖z‖ ≤ K*(B^2*(1+T)^2+B^3*T^2)*(‖ξT‖/Real.sqrt T) ∧
      ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = F T (Q ξT) →
        (∀ t : Icc (0:ℝ) T, ⟪m t,trace hT η t⟫ = 0) →
        Ray.historyForm hT hH (L z) (L z) ≤ Ray.historyForm hT hH η η ∧
          (Ray.historyForm hT hH η η = Ray.historyForm hT hH (L z) (L z) ↔ η = L z) := by
  intro F M H m K
  obtain ⟨hH,L,z,u,hL,hz₀,hzT,hu,hUD,hStation,hMin⟩ :=
    particleFlow_exists_fixedCarrier_history_minimizer hO hU hX hv hρ hρ₀ hmap hflow hMom hinit
      hT hC hD hm₀ hSlab Q hQ hOnto hInvBound hMBound hCoercive ξT
  let A (t : ℝ) : E →L[ℝ] Space := (F t).comp Q.toContinuousLinearMap
  let dA (t : ℝ) : E →L[ℝ] Space := (M t*F t).comp Q.toContinuousLinearMap
  have hFc : ContinuousOn F (Icc 0 T) :=
    (velocityJacobian_contDiffOn hO hX).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hSlab
  have hMc : ContinuousOn M (Icc 0 T) := fun t ht =>
    (hasDerivAt_flowLift hO hU hX hmap hflow (velocityJacobian_contDiffOn hU hv)
      (hSlab t ht)).continuousAt.continuousWithinAt
  have hQNorm (V : Space →L[ℝ] Space) : ‖V.comp Q.toContinuousLinearMap‖ ≤ ‖V‖ := by
    calc
      _ ≤ ‖V‖*‖Q.toContinuousLinearMap‖ := opNorm_comp_le _ _
      _ ≤ ‖V‖*1 := mul_le_mul_of_nonneg_left Q.norm_toContinuousLinearMap_le (norm_nonneg _)
      _ = _ := mul_one _
  have hForm (w : H1 (E := E) T) (hw : trace hT w (leftEndpoint hT.le) = 0) :
      |Ray.historyForm hT hH (L z) (L w)| ≤
        (B^2*(1+T)^2+B^3*T^2)*‖(z : Graph T E).snd‖*‖(w : Graph T E).snd‖ :=
    Ray.historyForm_fixedCarrier_abs_le hT hB A dA H
      (hFc.clm_comp continuousOn_const) ((hMc.clm_comp hFc).clm_comp continuousOn_const) hH
      (fun t ht => (hQNorm (F t)).trans (hBounds t ht).1)
      (fun t ht => (hQNorm (M t*F t)).trans (hBounds t ht).2.1)
      (fun t ht => (hBounds t ht).2.2) L (fun y => ⟨(hL y).2.1,(hL y).2.2.1⟩) z w hz₀ hw
  refine ⟨hH,L,z,u,hL,hz₀,hzT,hu,hUD,hStation,?_,hMin⟩
  exact Ray.history_fixedCarrier_reference_bound hT (by dsimp only [K]; positivity)
    (by positivity) hH L z ξT hz₀ hzT hStation ((hL z).2.2.2 hz₀) hForm

end ChaplyginBlowup.Acoustic
