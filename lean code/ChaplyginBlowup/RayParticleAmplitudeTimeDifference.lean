import ChaplyginBlowup.RayFlowCoefficientDifference
import ChaplyginBlowup.RayAmplitudeTimeDifference

/-! The actual particle flow supplies both coefficient differences for
the amplitude time graph. No independent neighboring ray is assumed. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open Ray TimeSobolev

set_option maxHeartbeats 5000000 in
theorem particleFlow_amplitude_time_difference {O U : Set SpaceTime}
    (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0,a) = a)
    {T B δ : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (a : Fin 2 → Space) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    (hSlab : ∀ i t, t ∈ Icc 0 T → (t,a i) ∈ O)
    (hInv : ∀ i t, t ∈ Icc 0 T → ‖inverseFlowJacobian X (t,a i)‖ ≤ B)
    (hM : ∀ i t, t ∈ Icc 0 T → ‖velocityJacobian v (flowLift X (t,a i))‖ ≤ B) :
    let F (i : Fin 2) (t : ℝ) := velocityJacobian X (t,a i)
    let M (i : Fin 2) (t : ℝ) := velocityJacobian v (flowLift X (t,a i))
    let m (i : Fin 2) (t : ℝ) := transportedPhaseCovector X m₀ (t,a i)
    (∀ t ∈ Icc 0 T, ‖F 1 t-F 0 t‖ ≤ δ ∧ ‖M 1 t*F 1 t-M 0 t*F 0 t‖ ≤ δ) →
    ∀ (u : Fin 2 → ℝ → Space),
    (∀ i t, t ∈ Icc 0 T → HasDerivAt (u i) (amplitudeRhs (M i t) (m i t) (u i t)) t) →
    ∀ (W : Fin 2 → TimeL2 T Space), (∀ i, (W i : ℝ → Space) =ᵐ[timeMeasure T] u i) →
    let D := B*‖W 1-W 0‖+(B+9*B^2)*δ*‖W 0‖
    ∃ z : H1 (E := Space) T,
      (z : Graph T Space).fst = W 1-W 0 ∧
      ((z : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
        (fun t => amplitudeRhs (M 1 t) (m 1 t) (u 1 t)-
          amplitudeRhs (M 0 t) (m 0 t) (u 0 t)) ∧
      (∀ t : Icc (0:ℝ) T, trace hT z t = u 1 t-u 0 t) ∧
      ‖(z : Graph T Space).snd‖ ≤ D ∧
      ‖trace hT z‖ ≤ ‖W 1-W 0‖/Real.sqrt T+Real.sqrt T*D := by
  intro F M m hVariation u hu W hW D
  have hUnit (i : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 T) : IsUnit (F i t) :=
    flowJacobian_isUnit ((hX.contDiffAt (hO.mem_nhds (hSlab i t ht))).differentiableAt (by simp))
      (flowDeterminant_pos hO hU hX hv hmap hflow hinit (hSlab i) ht).ne'
  have hMc (i : Fin 2) : ContinuousOn (M i) (Icc 0 T) := fun t ht =>
    (hasDerivAt_flowLift hO hU hX hmap hflow (velocityJacobian_contDiffOn hU hv)
      (hSlab i t ht)).continuousAt.continuousWithinAt
  have hRay (i : Fin 2) := particleFlow_ray hO hU hX hv hmap hflow hinit (hSlab i) hm₀
  have hmc (i : Fin 2) : ContinuousOn (m i) (Icc 0 T) :=
    fun t ht => ((hRay i).2 t ht).2.continuousAt.continuousWithinAt
  have hMatrix (t : ℝ) (ht : t ∈ Icc 0 T) : ‖M 1 t-M 0 t‖ ≤ (1+B)*B*δ :=
    matrix_difference_le_of_forward_difference (F 1 t) (F 0 t) (M 1 t) (M 0 t)
      (hUnit 1 t ht) hB hδ (hInv 1 t ht) (hM 0 t ht)
      (hVariation t ht).1 (hVariation t ht).2
  have hNormalized (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖NormedSpace.normalize (m 1 t)-NormedSpace.normalize (m 0 t)‖ ≤ 2*B*δ := by
    have h := inverse_transpose_normalized_difference_le (F 1 t) (F 0 t)
      (hUnit 1 t ht) (hUnit 0 t ht) hm₀
    refine h.trans ?_
    have hBound := mul_le_mul_of_nonneg_left
      (mul_le_mul (hInv 1 t ht) (hVariation t ht).1 (norm_nonneg _) hB) (by norm_num : (0:ℝ) ≤ 2)
    simpa only [mul_assoc,inverseFlowJacobian,F] using hBound
  obtain ⟨z,hVal,hDer,hTrace,hNorm,hSup⟩ := exists_amplitude_difference_timeGraph hT hB
    (show 0 ≤ (1+B)*B*δ by positivity) (show 0 ≤ 2*B*δ by positivity)
    M m u hMc hmc (fun i t ht => ((hRay i).2 t ht).1) hu hM hMatrix hNormalized W hW
  have hD : B*‖W 1-W 0‖+((1+B)*B*δ+4*B*(2*B*δ))*‖W 0‖ = D := by
    dsimp only [D]
    ring
  rw [hD] at hNorm hSup
  exact ⟨z,hVal,hDer,hTrace,hNorm,hSup⟩

end ChaplyginBlowup.Acoustic
