import ChaplyginBlowup.RayAmplitudeDifference

/-! The difference of two actual amplitude solutions has its own H¹
time graph. Its derivative and closed-time trace follow from the original
equations and the same L² representatives, with polynomial coefficients. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace
namespace ChaplyginBlowup.Ray
open TimeSobolev

private theorem amplitude_continuousOn {T : ℝ}
    {M : ℝ → Space →L[ℝ] Space} {m u : ℝ → Space}
    (hM : ContinuousOn M (Icc 0 T)) (hm : ContinuousOn m (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, m t ≠ 0) :
    ContinuousOn (fun t => amplitudeRhs (M t) (m t) (u t)) (Icc 0 T) := by
  have hc : ContinuousOn (fun t => 2*⟪m t,M t (u t)⟫/‖m t‖^2) (Icc 0 T) :=
    (continuousOn_const.mul (hm.inner (hM.clm_apply hu))).div (hm.norm.pow 2)
      (fun t ht => pow_ne_zero _ (norm_ne_zero_iff.mpr (hn t ht)))
  exact (hM.clm_apply hu).neg.add (hc.smul hm)

set_option maxHeartbeats 5000000 in
/-- The H¹ graph represents the difference of the given amplitudes, not
a newly selected solution. Both its derivative and its trace use that graph. -/
theorem exists_amplitude_difference_timeGraph {T A B C : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (M : Fin 2 → ℝ → Space →L[ℝ] Space) (m u : Fin 2 → ℝ → Space)
    (hM : ∀ i, ContinuousOn (M i) (Icc 0 T))
    (hm : ∀ i, ContinuousOn (m i) (Icc 0 T))
    (hn : ∀ i t, t ∈ Icc 0 T → m i t ≠ 0)
    (hu : ∀ i t, t ∈ Icc 0 T → HasDerivAt (u i)
      (amplitudeRhs (M i t) (m i t) (u i t)) t)
    (hBound : ∀ i t, t ∈ Icc 0 T → ‖M i t‖ ≤ A)
    (hMatrix : ∀ t ∈ Icc 0 T, ‖M 1 t-M 0 t‖ ≤ B)
    (hRay : ∀ t ∈ Icc 0 T,
      ‖NormedSpace.normalize (m 1 t)-NormedSpace.normalize (m 0 t)‖ ≤ C)
    (W : Fin 2 → TimeL2 T Space)
    (hW : ∀ i, (W i : ℝ → Space) =ᵐ[timeMeasure T] u i) :
    let D := A*‖W 1-W 0‖+(B+4*A*C)*‖W 0‖
    ∃ z : H1 (E := Space) T,
      (z : Graph T Space).fst = W 1-W 0 ∧
      ((z : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
        (fun t => amplitudeRhs (M 1 t) (m 1 t) (u 1 t)-
          amplitudeRhs (M 0 t) (m 0 t) (u 0 t)) ∧
      (∀ t : Icc (0:ℝ) T, trace hT z t = u 1 t-u 0 t) ∧
      ‖(z : Graph T Space).snd‖ ≤ D ∧
      ‖trace hT z‖ ≤ ‖W 1-W 0‖/Real.sqrt T+Real.sqrt T*D := by
  intro D
  let du (i : Fin 2) (t : ℝ) := amplitudeRhs (M i t) (m i t) (u i t)
  have huc (i : Fin 2) : ContinuousOn (u i) (Icc 0 T) :=
    fun t ht => (hu i t ht).continuousAt.continuousWithinAt
  have hdc (i : Fin 2) : ContinuousOn (du i) (Icc 0 T) :=
    amplitude_continuousOn (hM i) (hm i) (huc i) (hn i)
  obtain ⟨z,hVal,hDer,hTrace⟩ := exists_timeTestGraph hT ((huc 1).sub (huc 0))
    ((hdc 1).sub (hdc 0)) (fun t ht => (hu 1 t ht).sub (hu 0 t ht))
  have hVal' : (z : Graph T Space).fst = W 1-W 0 := by
    rw [hVal]
    apply Lp.ext
    filter_upwards [continuousTimeL2_ae ((huc 1).sub (huc 0)),
      Lp.coeFn_sub (W 1) (W 0),hW 1,hW 0] with t ht hs h₁ h₀
    simp only [ht,hs,h₁,h₀,Pi.sub_apply]
  have hRhs : ((z : Graph T Space).snd : ℝ → Space) =ᵐ[timeMeasure T]
      (fun t => du 1 t-du 0 t) := by
    rw [hDer]
    exact continuousTimeL2_ae ((hdc 1).sub (hdc 0))
  let V := continuousTimeL2 (((huc 1).sub (huc 0)).norm)
  let U := continuousTimeL2 ((huc 0).norm)
  have hVnorm : ‖V‖ = ‖W 1-W 0‖ := by
    have he : ∀ᵐ t ∂timeMeasure T, ‖V t‖ = ‖(W 1-W 0) t‖ := by
      filter_upwards [continuousTimeL2_ae (((huc 1).sub (huc 0)).norm),
        Lp.coeFn_sub (W 1) (W 0),hW 1,hW 0] with t ht hs h₁ h₀
      change V t = ‖u 1 t-u 0 t‖ at ht
      rw [ht,Real.norm_of_nonneg (norm_nonneg _),hs,Pi.sub_apply,h₁,h₀]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.symm.le))
  have hUnorm : ‖U‖ = ‖W 0‖ := by
    have he : ∀ᵐ t ∂timeMeasure T, ‖U t‖ = ‖W 0 t‖ := by
      filter_upwards [continuousTimeL2_ae ((huc 0).norm),hW 0] with t ht h₀
      change U t = ‖u 0 t‖ at ht
      rw [ht,Real.norm_of_nonneg (norm_nonneg _),h₀]
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.symm.le))
  let K := B+4*A*C
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hPoint (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖du 1 t-du 0 t‖ ≤ A*‖u 1 t-u 0 t‖+K*‖u 0 t‖ := by
    refine (amplitudeRhs_sub_norm_le (M 1 t) (M 0 t) (hn 1 t ht) (hn 0 t ht)
      (u 1 t) (u 0 t)).trans ?_
    refine add_le_add (mul_le_mul_of_nonneg_right (hBound 1 t ht) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (add_le_add (hMatrix t ht) ?_) (norm_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hBound 0 t ht) (by norm_num))
      (hRay t ht) (norm_nonneg _) (by positivity)
  have hNorm : ‖(z : Graph T Space).snd‖ ≤ D := by
    calc
      _ ≤ ‖A • V+K • U‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [hRhs,continuousTimeL2_ae (((huc 1).sub (huc 0)).norm),
          continuousTimeL2_ae ((huc 0).norm),Lp.coeFn_add (A • V) (K • U),
          Lp.coeFn_smul A V,Lp.coeFn_smul K U,
          ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
          with t hz hv' hu' hs ha hk ht
        change V t = ‖u 1 t-u 0 t‖ at hv'
        change U t = ‖u 0 t‖ at hu'
        change (A • V) t = A*V t at ha
        change (K • U) t = K*U t at hk
        rw [hz,hs,Pi.add_apply,ha,hk,hv',hu',Real.norm_eq_abs]
        exact (hPoint t (Ioc_subset_Icc_self ht)).trans (le_abs_self _)
      _ ≤ ‖A • V‖+‖K • U‖ := norm_add_le _ _
      _ = D := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg hA,Real.norm_of_nonneg hK,hVnorm,hUnorm]
  refine ⟨z,hVal',hRhs,hTrace,hNorm,?_⟩
  have h := trace_norm_le hT z
  rw [hVal'] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg T)))

end ChaplyginBlowup.Ray
