import ChaplyginBlowup.RayClosedHistoryFixedCarrier
import ChaplyginBlowup.RayHistoryFixedCarrierStationarity
import ChaplyginBlowup.TimeOperatorH1Difference

/-! Compare two actual closed history amplitudes with one common
terminal coordinate in the fixed transverse plane. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev Acoustic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 11500000 in
theorem closed_history_label_variation
    {X v : SpaceTime → Space} {m₀ : Space} {T B δ : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hδ : 0 ≤ δ)
    (a : Fin 2 → Space) (Q : E →ₗᵢ[ℝ] Space) (ξT : E)
    (onto : ∀ y : Space, ⟪m₀,y⟫_ℝ = 0 → ∃ ξ, Q ξ = y)
    (tangent : ∀ ξ, ⟪m₀,Q ξ⟫_ℝ = 0)
    (H : Fin 2 → ℝ → Space →L[ℝ] Space) (u : Fin 2 → ℝ → Space)
    (hH : ∀ i, ContinuousOn (H i) (Icc 0 T)) :
    let F (i : Fin 2) (t : ℝ) := velocityJacobian X (t,a i)
    let M (i : Fin 2) (t : ℝ) := velocityJacobian v (flowLift X (t,a i))
    let m (i : Fin 2) (t : ℝ) := transportedPhaseCovector X m₀ (t,a i)
    let K := 2*(1+T^2)*(B*(1+B*T))^2
    let P := 2*B*(1+T)^2+3*B^2*T^2
    let R := K*(B^2*(1+T)^2+B^3*T^2)*(‖ξT‖/Real.sqrt T)
    (∀ i t, t ∈ Icc 0 T → IsUnit (F i t)) →
    (∀ i t, t ∈ Icc 0 T → HasDerivWithinAt (F i) (M i t*F i t) (Icc 0 T) t) →
    (∀ i, ContinuousOn (M i) (Icc 0 T)) →
    (∀ i t, t ∈ Icc 0 T → ‖inverseFlowJacobian X (t,a i)‖ ≤ B ∧ ‖M i t‖ ≤ B) →
    (∀ i t, t ∈ Icc 0 T → ‖F i t‖ ≤ B ∧ ‖M i t*F i t‖ ≤ B ∧ ‖H i t‖ ≤ B) →
    (∀ t ∈ Icc 0 T, ‖F 1 t-F 0 t‖ ≤ δ ∧
      ‖M 1 t*F 1 t-M 0 t*F 0 t‖ ≤ δ ∧ ‖H 1 t-H 0 t‖ ≤ δ) →
    (∀ i (w : H1 (E := Space) T), trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT (hH i) w w) →
    (∀ i, IsTransverseH1History hT (hH i) (M i) (m i) (F i T (Q ξT)) (u i)) →
    ∃ W : Fin 2 → TimeL2 T Space,
      (∀ i, (W i : ℝ → Space) =ᵐ[timeMeasure T] u i) ∧ (∀ i, ‖W i‖ ≤ B*R) ∧
      ‖W 1-W 0‖ ≤ (B*K*P+1)*δ*R := by
  classical
  intro F M m K P R hUnit dF hMc invBounds hBounds hVariation hCoercive histories
  have hFamily (i : Fin 2) := IsTransverseH1History.to_fixed_carrier (a := a i) (X := X) (v := v)
    hT hB hB.le hB.le (hH i) Q ξT onto tangent (hUnit i) (dF i) (hMc i)
    (invBounds i) (hBounds i) (hCoercive i) (histories i)
  choose L z hL hz₀ hzT hUD hStation hNorm using hFamily
  let A (i : Fin 2) (t : ℝ) : E →L[ℝ] Space := (F i t).comp Q.toContinuousLinearMap
  let dA (i : Fin 2) (t : ℝ) : E →L[ℝ] Space := (M i t*F i t).comp Q.toContinuousLinearMap
  have hFc (i : Fin 2) : ContinuousOn (F i) (Icc 0 T) :=
    fun t ht => (dF i t ht).continuousWithinAt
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
  let V := P*δ*‖(z 0 : Graph T E).snd‖
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hDifference (ζ : H1 (E := E) T)
      (hζ₀ : trace hT ζ (leftEndpoint hT.le) = 0)
      (_hζT : trace hT ζ (rightEndpoint hT.le) = 0) :
      |Ray.historyForm hT (hH 1) (L 1 (z 0)) (L 1 ζ)-
        Ray.historyForm hT (hH 0) (L 0 (z 0)) (L 0 ζ)| ≤ V*‖(ζ : Graph T E).snd‖ :=
    Ray.historyForm_fixedCarrier_difference_le hT hB.le hδ (A 1) (A 0) (dA 1) (dA 0)
      (H 1) (H 0) (hAc 1) (hAc 0) (hdAc 1) (hdAc 0) (hH 1) (hH 0)
      (hAC 1) (hAC 0) (hdAC 1) (hdAC 0) (fun t ht => (hBounds 1 t ht).2.2)
      hΔA hΔdA (fun t ht => (hVariation t ht).2.2) (L 1) (L 0)
      (fun y => ⟨(hL 1 y).2.1,(hL 1 y).2.2.1⟩)
      (fun y => ⟨(hL 0 y).2.1,(hL 0 y).2.2.1⟩) (z 0) ζ (hz₀ 0) hζ₀
  have hComparison := Ray.history_fixedCarrier_stationary_difference_bound hT hK hV
    (hH 0) (hH 1) (L 0) (L 1) (z 0) (z 1) (hz₀ 0) (hz₀ 1)
    ((hzT 1).trans (hzT 0).symm) (hStation 0) (hStation 1)
    (fun ζ hζ₀ _ => (hL 1 ζ).2.2.2 hζ₀) hDifference
  have huc (i : Fin 2) : ContinuousOn (u i) (Icc 0 T) := by
    obtain ⟨_,_,_,_,_,rate,_⟩ := histories i
    exact fun t ht => (rate t ht).continuousAt.continuousWithinAt
  let W (i : Fin 2) : TimeL2 T Space := continuousTimeL2 (huc i)
  have hW (i : Fin 2) : (W i : ℝ → Space) =ᵐ[timeMeasure T] u i := continuousTimeL2_ae (huc i)
  have hWA (i : Fin 2) : (W i : ℝ → Space) =ᵐ[timeMeasure T]
      fun t => A i t ((z i : Graph T E).snd t) := by
    filter_upwards [hW i,hUD i] with t hw hd
    exact hw.trans hd.symm
  have hDerivativeDifference : ‖(z 1 : Graph T E).snd-(z 0 : Graph T E).snd‖ ≤ K*V :=
    (WithLp.norm_snd_le _ ((z 1-z 0 : H1 (E := E) T) : Graph T E)).trans hComparison.2
  have hWNorm (i : Fin 2) : ‖W i‖ ≤ B*R :=
    (timeOperator_norm_le (A i) (hAC i) _ _ (hWA i)).trans
      (mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le _ (z i : Graph T E)).trans (hNorm i)) hB.le)
  have hAmplitude := timeOperator_twoInputs_sub_norm_le (A 1) (A 0) (hAc 1) (hAC 1) hΔA
    (z 1 : Graph T E).snd (z 0 : Graph T E).snd (W 1) (W 0) (hWA 1) (hWA 0)
  have factor : ‖(z 0 : Graph T E).snd‖ ≤ R := (WithLp.norm_snd_le _ (z 0 : Graph T E)).trans (hNorm 0)
  refine ⟨W,hW,hWNorm,?_⟩
  have nonnegative : 0 ≤ P := by dsimp only [P]; positivity
  have estimate : B*(K*V)+δ*‖(z 0 : Graph T E).snd‖ ≤ (B*K*P+1)*δ*R := calc
    _ = (B*K*P+1)*δ*‖(z 0 : Graph T E).snd‖ := by dsimp only [V]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left factor
      (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hB.le hK.le) nonnegative) zero_le_one) hδ)
  exact (hAmplitude.trans (add_le_add (mul_le_mul_of_nonneg_left hDerivativeDifference hB.le) le_rfl)).trans estimate

end ChaplyginBlowup.Ray
