import ChaplyginBlowup.RayClosedHistoryLabelVariation
import ChaplyginBlowup.RayAmplitudeTimeDifference
import ChaplyginBlowup.RayFlowCoefficientDifference

/-! The fixed-coordinate history comparison gives actual amplitude
bounds and label differences up to and including the activation trace. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev Acoustic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 18000000 in
theorem closed_history_label_trace_variation
    {X v : SpaceTime → Space} {m₀ : Space} {T B δ : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hδ : 0 ≤ δ) (hn : m₀ ≠ 0)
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
    let Wc := (B*K*P+1)*R
    let Dc := B*Wc+(B+9*B^2)*(B*R)
    (∀ i t, t ∈ Icc 0 T → IsUnit (F i t)) →
    (∀ i t, t ∈ Icc 0 T → HasDerivWithinAt (F i) (M i t*F i t) (Icc 0 T) t) →
    (∀ i, ContinuousOn (M i) (Icc 0 T)) →
    (∀ i, ContinuousOn (m i) (Icc 0 T)) →
    (∀ i t, t ∈ Icc 0 T → ‖inverseFlowJacobian X (t,a i)‖ ≤ B ∧ ‖M i t‖ ≤ B) →
    (∀ i t, t ∈ Icc 0 T → ‖F i t‖ ≤ B ∧ ‖M i t*F i t‖ ≤ B ∧ ‖H i t‖ ≤ B) →
    (∀ t ∈ Icc 0 T, ‖F 1 t-F 0 t‖ ≤ δ ∧
      ‖M 1 t*F 1 t-M 0 t*F 0 t‖ ≤ δ ∧ ‖H 1 t-H 0 t‖ ≤ δ) →
    (∀ i (w : H1 (E := Space) T), trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT (hH i) w w) →
    (∀ i, IsTransverseH1History hT (hH i) (M i) (m i) (F i T (Q ξT)) (u i)) →
    ∀ t ∈ Icc 0 T, ‖u 1 t-u 0 t‖ ≤ (Wc/Real.sqrt T+Real.sqrt T*Dc)*δ := by
  intro F M m K P R Wc Dc hUnit dF hMc hmc invBounds hBounds hVariation hCoercive histories
  obtain ⟨W,hW,hWN,hWD⟩ := closed_history_label_variation (X := X) (v := v) hT hB hδ a Q ξT
    onto tangent H u hH hUnit dF hMc invBounds hBounds hVariation hCoercive histories
  have hu (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (u i)
      (amplitudeRhs (M i t) (m i t) (u i t)) t := by
    obtain ⟨_,_,_,_,_,rate,_⟩ := histories i
    exact rate t ht
  have nonzero (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : m i t ≠ 0 := by
    intro he
    have pull := transportedPhaseCovector_pullback (hUnit i t ht) m₀
    change (F i t).adjoint (m i t) = m₀ at pull
    rw [he,map_zero] at pull
    exact hn pull.symm
  have matrices (t : ℝ) (ht : t ∈ Icc 0 T) : ‖M 1 t-M 0 t‖ ≤ (1+B)*B*δ :=
    matrix_difference_le_of_forward_difference (F 1 t) (F 0 t) (M 1 t) (M 0 t)
      (hUnit 1 t ht) hB.le hδ (invBounds 1 t ht).1 (invBounds 0 t ht).2
      (hVariation t ht).1 (hVariation t ht).2.1
  have normals (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖NormedSpace.normalize (m 1 t)-NormedSpace.normalize (m 0 t)‖ ≤ 2*B*δ := by
    refine (inverse_transpose_normalized_difference_le (F 1 t) (F 0 t)
      (hUnit 1 t ht) (hUnit 0 t ht) hn).trans ?_
    have cap := mul_le_mul_of_nonneg_left
      (mul_le_mul (invBounds 1 t ht).1 (hVariation t ht).1 (norm_nonneg _) hB.le) (by norm_num : (0:ℝ) ≤ 2)
    simpa only [mul_assoc,inverseFlowJacobian,F] using cap
  obtain ⟨w,_,_,tr,_,sup⟩ := exists_amplitude_difference_timeGraph hT hB.le
    (show 0 ≤ (1+B)*B*δ by positivity) (show 0 ≤ 2*B*δ by positivity) M m u hMc hmc nonzero hu
    (fun i t ht => (invBounds i t ht).2) matrices normals W hW
  have hD : B*‖W 1-W 0‖+((1+B)*B*δ+4*B*(2*B*δ))*‖W 0‖ ≤ Dc*δ := calc
    _ ≤ B*((B*K*P+1)*δ*R)+((1+B)*B*δ+4*B*(2*B*δ))*(B*R) :=
      add_le_add (mul_le_mul_of_nonneg_left hWD hB.le)
        (mul_le_mul_of_nonneg_left (hWN 0) (by positivity))
    _ = _ := by dsimp only [Dc,Wc]; ring
  intro t ht
  have eval := (trace hT w).norm_coe_le_norm (⟨t,ht⟩ : Icc (0:ℝ) T)
  rw [tr ⟨t,ht⟩] at eval
  refine eval.trans (sup.trans ?_)
  calc
    _ ≤ (Wc*δ)/Real.sqrt T+Real.sqrt T*(Dc*δ) := add_le_add
      (div_le_div_of_nonneg_right (hWD.trans_eq (by dsimp only [Wc]; ring)) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg _))
    _ = _ := by ring

end ChaplyginBlowup.Ray
