import ChaplyginBlowup.RayClosedHistoryFixedCarrier
import ChaplyginBlowup.TimeOperatorH1Difference
import ChaplyginBlowup.RayHistoryAmplitudeBound

/-! The actual stationary closed history has a polynomial uniform
amplitude trace, with the same prescribed transverse endpoint. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev Acoustic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 12500000 in
theorem closed_history_amplitude_bound
    {X v : SpaceTime → Space} {m₀ a : Space} {T B : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hn : m₀ ≠ 0) (Q : E →ₗᵢ[ℝ] Space) (ξT : E)
    (onto : ∀ y : Space, ⟪m₀,y⟫_ℝ = 0 → ∃ ξ, Q ξ = y)
    (tangent : ∀ ξ, ⟪m₀,Q ξ⟫_ℝ = 0)
    (H : ℝ → Space →L[ℝ] Space) (u : ℝ → Space) (hH : ContinuousOn H (Icc 0 T)) :
    let F (t : ℝ) := velocityJacobian X (t,a)
    let M (t : ℝ) := velocityJacobian v (flowLift X (t,a))
    let m (t : ℝ) := transportedPhaseCovector X m₀ (t,a)
    let K := 2*(1+T^2)*(B*(1+B*T))^2
    let R := K*(B^2*(1+T)^2+B^3*T^2)*(‖ξT‖/Real.sqrt T)
    (∀ t ∈ Icc 0 T, IsUnit (F t)) →
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun t => F t) (M t*F t) (Icc 0 T) t) →
    ContinuousOn M (Icc 0 T) → ContinuousOn m (Icc 0 T) →
    (∀ t ∈ Icc 0 T, ‖inverseFlowJacobian X (t,a)‖ ≤ B ∧ ‖M t‖ ≤ B) →
    (∀ t ∈ Icc 0 T, ‖F t‖ ≤ B ∧ ‖M t*F t‖ ≤ B ∧ ‖H t‖ ≤ B) →
    (∀ (w : H1 (E := Space) T), trace hT w (leftEndpoint hT.le) = 0 →
      (1/2:ℝ)*‖(w : Graph T Space).snd‖^2 ≤ historyForm hT hH w w) →
    IsTransverseH1History hT hH M m (F T (Q ξT)) u →
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ (1/Real.sqrt T+Real.sqrt T*B)*(B*R) := by
  intro F M m K R hUnit dF hMc hmc invBounds hBounds hCoercive history
  obtain ⟨_,z,_,_,_,hzae,_,hNorm⟩ := history.to_fixed_carrier
    (X := X) (v := v) (a := a) hT hB hB.le hB.le hH Q ξT onto tangent hUnit dF hMc
    invBounds hBounds hCoercive
  have hu (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt u (amplitudeRhs (M t) (m t) (u t)) t := by
    obtain ⟨_,_,_,_,_,rate,_⟩ := history
    exact rate t ht
  have hnonzero (t : ℝ) (ht : t ∈ Icc 0 T) : m t ≠ 0 := by
    intro zero
    have pull := transportedPhaseCovector_pullback (hUnit t ht) m₀
    change (F t).adjoint (m t) = m₀ at pull
    rw [zero,map_zero] at pull
    exact hn pull.symm
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have hMu := hMc.clm_apply huc
  have coeff : ContinuousOn (fun t => 2*⟪m t,M t (u t)⟫_ℝ/‖m t‖^2) (Icc 0 T) :=
    (continuousOn_const.mul (hmc.inner hMu)).div (hmc.norm.pow 2)
      (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr (hnonzero t ht)))
  have hdu : ContinuousOn (fun t => amplitudeRhs (M t) (m t) (u t)) (Icc 0 T) :=
    hMu.neg.add (coeff.smul hmc)
  let W : TimeL2 T Space := continuousTimeL2 huc
  let A (t : ℝ) : E →L[ℝ] Space := (F t).comp Q.toContinuousLinearMap
  have hAc : ContinuousOn A (Icc 0 T) :=
    (show ContinuousOn F (Icc 0 T) from fun t ht => (dF t ht).continuousWithinAt).clm_comp continuousOn_const
  have hAn (t : ℝ) (ht : t ∈ Icc 0 T) : ‖A t‖ ≤ B :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) Q.norm_toContinuousLinearMap_le).trans
      (hBounds t ht).1)
  have hW : (W : ℝ → Space) =ᵐ[timeMeasure T] u := continuousTimeL2_ae huc
  have hWA : (W : ℝ → Space) =ᵐ[timeMeasure T] fun t => A t ((z : Graph T E).snd t) := by
    filter_upwards [hW,hzae] with t read identity
    exact read.trans identity.symm
  have WNorm : ‖W‖ ≤ B*R := (timeOperator_norm_le A hAn _ _ hWA).trans
    (mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le _ (z : Graph T E)).trans hNorm) hB.le)
  have hlo := history_amplitude_trace_le hT hB.le (fun t ht => (invBounds t ht).2)
    hu hdu (fun _ _ => rfl)
  have l2 : Real.sqrt (∫ s in 0..T, ‖u s‖^2) = ‖W‖ := by
    rw [← timeL2_norm_sq_of_ae hT.le hW,Real.sqrt_sq (norm_nonneg W)]
  intro t ht
  exact (hlo t ht).trans (by rw [l2]; exact mul_le_mul_of_nonneg_left WNorm (by positivity))

end ChaplyginBlowup.Ray
