import ChaplyginBlowup.RayParticleFixedCarrierMinimum
import ChaplyginBlowup.RayHistoryFixedCarrierStationarity

/-! Construct and compare the actual history minimizers on two labels of
the same initialized particle flow, with the same fixed terminal coordinate. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Actual two-label history construction. The form variation is computed
from the same physical F, F_t=M F and enthalpy Hessian; the path difference
is obtained from their stationary equations on a common fixed carrier. -/
theorem particleFlow_exists_twoLabel_history_comparison {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hρ₀ : ∀ z ∈ U, ρ z ≠ 0)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hMom : ∀ z ∈ U, momentumResidual ρ v z = 0)
    (hinit : ∀ a, X (0,a) = a)
    {T C D B δ : ℝ} (hT : 0 < T) (hC : 0 < C) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (a : Fin 2 → Space) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hSlab : ∀ i t, t ∈ Icc 0 T → (t,a i) ∈ O)
    (Q : E →ₗᵢ[ℝ] Space) (hQ : ∀ z, ⟪m₀,Q z⟫ = 0)
    (hOnto : ∀ z : Space, ⟪m₀,z⟫ = 0 → ∃ y : E, Q y = z)
    (hInvBound : ∀ i t, t ∈ Icc 0 T → ‖inverseFlowJacobian X (t,a i)‖ ≤ C)
    (hMBound : ∀ i t, t ∈ Icc 0 T → ‖velocityJacobian v (flowLift X (t,a i))‖ ≤ D)
    (hCoercive : ∀ i, ∀ w : H1 (E := Space) T,
      trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ ∫ t in 0..T,
        ‖(w : Graph T Space).snd t‖^2-
          ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a i))
            (traceExtension hT.le (trace hT w) t),traceExtension hT.le (trace hT w) t⟫)
    (ξT : E) :
    let F (i : Fin 2) (t : ℝ) := velocityJacobian X (t,a i)
    let M (i : Fin 2) (t : ℝ) := velocityJacobian v (flowLift X (t,a i))
    let H (i : Fin 2) (t : ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (flowLift X (t,a i))
    let m (i : Fin 2) (t : ℝ) := transportedPhaseCovector X m₀ (t,a i)
    let K := 2*(1+T^2)*(C*(1+D*T))^2
    (∀ i t, t ∈ Icc 0 T → ‖F i t‖ ≤ B ∧ ‖M i t*F i t‖ ≤ B ∧ ‖H i t‖ ≤ B) →
    (∀ t ∈ Icc 0 T, ‖F 1 t-F 0 t‖ ≤ δ ∧
      ‖M 1 t*F 1 t-M 0 t*F 0 t‖ ≤ δ ∧ ‖H 1 t-H 0 t‖ ≤ δ) →
    ∃ hH : ∀ i, ContinuousOn (H i) (Icc 0 T),
    ∃ (L : Fin 2 → H1 (E := E) T →L[ℝ] H1 (E := Space) T)
      (z : Fin 2 → H1 (E := E) T) (u : Fin 2 → ℝ → Space),
      (∀ i y, ∀ t : Icc (0:ℝ) T, trace hT (L i y) t = F i t (Q (trace hT y t))) ∧
      (∀ i, trace hT (z i) (leftEndpoint hT.le) = 0 ∧ trace hT (z i) (rightEndpoint hT.le) = ξT) ∧
      (∀ i t, t ∈ Icc 0 T → HasDerivAt (u i) (Ray.amplitudeRhs (M i t) (m i t) (u i t)) t) ∧
      (∀ i, ∀ᵐ t ∂timeMeasure T, F i t (Q ((z i : Graph T E).snd t)) = u i t) ∧
      (∀ i, ∀ η : H1 (E := Space) T, trace hT η (leftEndpoint hT.le) = 0 →
        trace hT η (rightEndpoint hT.le) = F i T (Q ξT) →
        (∀ t : Icc (0:ℝ) T, ⟪m i t,trace hT η t⟫ = 0) →
        Ray.historyForm hT (hH i) (L i (z i)) (L i (z i)) ≤ Ray.historyForm hT (hH i) η η ∧
          (Ray.historyForm hT (hH i) η η = Ray.historyForm hT (hH i) (L i (z i)) (L i (z i)) ↔ η = L i (z i))) ∧
      ‖z 1-z 0‖ ≤ K*((2*B*(1+T)^2+3*B^2*T^2)*δ*‖(z 0 : Graph T E).snd‖) ∧
      ∃ W : Fin 2 → TimeL2 T Space,
        (∀ i, (W i : ℝ → Space) =ᵐ[timeMeasure T] u i) ∧
        ‖W 1-W 0‖ ≤ (B*K*(2*B*(1+T)^2+3*B^2*T^2)+1)*δ*‖(z 0 : Graph T E).snd‖ := by
  classical
  intro F M H m K hBounds hVariation
  have hFamily (i : Fin 2) := particleFlow_exists_fixedCarrier_history_minimizer
    hO hU hX hv hρ hρ₀ hmap hflow hMom hinit hT hC hD hm₀ (hSlab i)
    Q hQ hOnto (hInvBound i) (hMBound i) (hCoercive i) ξT
  choose hH L z u hL hz₀ hzT hu hUD hStation hMin using hFamily
  let A (i : Fin 2) (t : ℝ) : E →L[ℝ] Space := (F i t).comp Q.toContinuousLinearMap
  let dA (i : Fin 2) (t : ℝ) : E →L[ℝ] Space := (M i t*F i t).comp Q.toContinuousLinearMap
  have hFc (i : Fin 2) : ContinuousOn (F i) (Icc 0 T) :=
    (velocityJacobian_contDiffOn hO hX).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (hSlab i)
  have hMc (i : Fin 2) : ContinuousOn (M i) (Icc 0 T) := fun t ht =>
    (hasDerivAt_flowLift hO hU hX hmap hflow (velocityJacobian_contDiffOn hU hv)
      (hSlab i t ht)).continuousAt.continuousWithinAt
  have hAc (i : Fin 2) : ContinuousOn (A i) (Icc 0 T) := (hFc i).clm_comp continuousOn_const
  have hdAc (i : Fin 2) : ContinuousOn (dA i) (Icc 0 T) :=
    ((hMc i).clm_comp (hFc i)).clm_comp continuousOn_const
  have hQNorm (V : Space →L[ℝ] Space) : ‖V.comp Q.toContinuousLinearMap‖ ≤ ‖V‖ := by
    calc
      _ ≤ ‖V‖*‖Q.toContinuousLinearMap‖ := opNorm_comp_le _ _
      _ ≤ ‖V‖*1 := mul_le_mul_of_nonneg_left Q.norm_toContinuousLinearMap_le (norm_nonneg _)
      _ = _ := mul_one _
  have hAC (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖A i t‖ ≤ B :=
    (hQNorm (F i t)).trans (hBounds i t ht).1
  have hdAC (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : ‖dA i t‖ ≤ B :=
    (hQNorm (M i t*F i t)).trans (hBounds i t ht).2.1
  have hΔA (t : ℝ) (ht : t ∈ Icc 0 T) : ‖A 1 t-A 0 t‖ ≤ δ := by
    have he : A 1 t-A 0 t = (F 1 t-F 0 t).comp Q.toContinuousLinearMap := by ext x; rfl
    rw [he]
    exact (hQNorm _).trans (hVariation t ht).1
  have hΔdA (t : ℝ) (ht : t ∈ Icc 0 T) : ‖dA 1 t-dA 0 t‖ ≤ δ := by
    have he : dA 1 t-dA 0 t = (M 1 t*F 1 t-M 0 t*F 0 t).comp Q.toContinuousLinearMap := by ext x; rfl
    rw [he]
    exact (hQNorm _).trans (hVariation t ht).2.1
  let V := (2*B*(1+T)^2+3*B^2*T^2)*δ*‖(z 0 : Graph T E).snd‖
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hDifference (ζ : H1 (E := E) T)
      (hζ₀ : trace hT ζ (leftEndpoint hT.le) = 0)
      (_hζT : trace hT ζ (rightEndpoint hT.le) = 0) :
      |Ray.historyForm hT (hH 1) (L 1 (z 0)) (L 1 ζ)-
        Ray.historyForm hT (hH 0) (L 0 (z 0)) (L 0 ζ)| ≤ V*‖(ζ : Graph T E).snd‖ :=
    Ray.historyForm_fixedCarrier_difference_le hT hB hδ (A 1) (A 0) (dA 1) (dA 0)
      (H 1) (H 0) (hAc 1) (hAc 0) (hdAc 1) (hdAc 0) (hH 1) (hH 0)
      (hAC 1) (hAC 0) (hdAC 1) (hdAC 0) (fun t ht => (hBounds 1 t ht).2.2)
      hΔA hΔdA (fun t ht => (hVariation t ht).2.2) (L 1) (L 0)
      (fun y => ⟨(hL 1 y).2.1,(hL 1 y).2.2.1⟩)
      (fun y => ⟨(hL 0 y).2.1,(hL 0 y).2.2.1⟩) (z 0) ζ (hz₀ 0) hζ₀
  have hComparison := Ray.history_fixedCarrier_stationary_difference_bound hT hK hV
    (hH 0) (hH 1) (L 0) (L 1) (z 0) (z 1) (hz₀ 0) (hz₀ 1)
    ((hzT 1).trans (hzT 0).symm) (hStation 0) (hStation 1)
    (fun ζ hζ₀ _ => (hL 1 ζ).2.2.2 hζ₀) hDifference
  have huc (i : Fin 2) : ContinuousOn (u i) (Icc 0 T) :=
    fun t ht => (hu i t ht).continuousAt.continuousWithinAt
  let W (i : Fin 2) : TimeL2 T Space := continuousTimeL2 (huc i)
  have hW (i : Fin 2) : (W i : ℝ → Space) =ᵐ[timeMeasure T] u i := continuousTimeL2_ae (huc i)
  have hWA (i : Fin 2) : (W i : ℝ → Space) =ᵐ[timeMeasure T]
      fun t => A i t ((z i : Graph T E).snd t) := by
    filter_upwards [hW i,hUD i] with t hw hd
    exact hw.trans hd.symm
  have hDerivativeDifference : ‖(z 1 : Graph T E).snd-(z 0 : Graph T E).snd‖ ≤ K*V :=
    (WithLp.norm_snd_le _ ((z 1-z 0 : H1 (E := E) T) : Graph T E)).trans hComparison.2
  have hAmplitude := timeOperator_twoInputs_sub_norm_le (A 1) (A 0) (hAc 1) (hAC 1) hΔA
    (z 1 : Graph T E).snd (z 0 : Graph T E).snd (W 1) (W 0) (hWA 1) (hWA 0)
  refine ⟨hH,L,z,u,fun i y => (hL i y).1,fun i => ⟨hz₀ i,hzT i⟩,hu,hUD,hMin,hComparison.2,W,hW,?_⟩
  calc
    _ ≤ B*(K*V)+δ*‖(z 0 : Graph T E).snd‖ := hAmplitude.trans
      (add_le_add (mul_le_mul_of_nonneg_left hDerivativeDifference hB) le_rfl)
    _ = _ := by dsimp only [V]; ring

end ChaplyginBlowup.Acoustic
