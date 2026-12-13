import ChaplyginBlowup.TimeSobolevWeak
import ChaplyginBlowup.TimeInnerParts

/-! The left trace can be identified by one additional time test meeting the left endpoint. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem memLp_top_timeSlab_of_continuousOn {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f ∞ (timeMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t (Ioc_subset_Icc_self ht)

theorem timeIntegral_smul_inner {T : ℝ} (u : TimeL2 T H) {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc 0 T)) (v : H) :
    ⟪∫ t, χ t • u t ∂timeMeasure T,v⟫ = ∫ t, χ t * ⟪u t,v⟫ ∂timeMeasure T := by
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure,Real.volume_Ioc]⟩
  let L : H →L[ℝ] ℝ := (innerSL ℝ (E := H)).flip v
  have hu : Integrable (u : ℝ → H) (timeMeasure T) := (Lp.memLp u).integrable (by norm_num)
  have hI : Integrable (fun t => χ t • u t) (timeMeasure T) :=
    hu.smul_of_top_right (memLp_top_timeSlab_of_continuousOn hχ)
  change L (∫ t, χ t • u t ∂timeMeasure T) = _
  rw [← L.integral_comp_comm hI]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  rfl

theorem hasDerivAt_affine_time_test (T t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - s/T) (-(1/T)) t := by
  have h := ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).div_const T))
  change HasDerivAt (fun s : ℝ => 1 - s/T) ((0:ℝ) - 1/T) t at h
  rwa [zero_sub] at h

set_option maxHeartbeats 2400000 in
/-- The weak derivative identity in the interior and the affine boundary
test determine the actual continuous time graph and its prescribed initial value. -/
theorem exists_H1_trace_of_weakCauchy_tests {T : ℝ} (hT : 0 < T)
    (u v : TimeL2 T H) (x : H)
    (h : ∀ φ : 𝓓(timeInterior T, ℝ),
      (∫ t, deriv (φ : ℝ → ℝ) t • u t ∂timeMeasure T) +
        (∫ t, φ t • v t ∂timeMeasure T) = 0)
    (hBoundary : (∫ t, (-(1/T):ℝ) • u t ∂timeMeasure T) +
      (∫ t, (1-t/T:ℝ) • v t ∂timeMeasure T) + x = 0) :
    ∃ w : H1 (E := H) T, (w : Graph T H) = WithLp.toLp 2 (u,v) ∧
      trace hT w (leftEndpoint hT.le) = x := by
  let μ := timeMeasure T
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
  let w : H1 (E := H) T := ⟨WithLp.toLp 2 (u,v),mem_H1_of_weak_time_test hT u v h⟩
  refine ⟨w,rfl,?_⟩
  apply ext_inner_right ℝ
  intro e
  let χ (t : ℝ) := 1 - t/T
  have hχ : ContDiff ℝ ∞ χ := by
    change ContDiff ℝ ∞ (fun t : ℝ => 1 - t/T)
    exact contDiff_const.sub (contDiff_id.div_const T)
  let φ : smoothPaths H := ⟨fun t => χ t • e,hχ.smul contDiff_const⟩
  let z := smoothInH1 T φ
  have hDeriv (t : ℝ) : deriv (φ : ℝ → H) t = (-(1/T):ℝ) • e := by
    exact ((hasDerivAt_affine_time_test T t).smul_const e).deriv
  have h₀ : trace hT z (leftEndpoint hT.le) = e := by
    rw [show z = smoothInH1 T φ from rfl,trace_smooth,smoothTrace_apply]
    change χ 0 • e = e
    simp [χ]
  have hEnd : trace hT z (rightEndpoint hT.le) = 0 := by
    rw [show z = smoothInH1 T φ from rfl,trace_smooth,smoothTrace_apply]
    change χ T • e = 0
    simp [χ,hT.ne']
  let A := ∫ t, (-(1/T):ℝ) • u t ∂μ
  let B := ∫ t, χ t • v t ∂μ
  have hA : ⟪u,(z : Graph T H).snd⟫ = ⟪A,e⟫ := by
    have he : ⟪A,e⟫ = ∫ t, (-(1/T):ℝ) * ⟪u t,e⟫ ∂μ :=
      timeIntegral_smul_inner u (χ := fun _ => -(1/T)) continuousOn_const e
    rw [he,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothGraph_snd_ae T φ] with t ht
    change (z : Graph T H).snd t = deriv (φ : ℝ → H) t at ht
    rw [ht,hDeriv,real_inner_smul_right]
  have hB : ⟪v,(z : Graph T H).fst⟫ = ⟪B,e⟫ := by
    have he : ⟪B,e⟫ = ∫ t, χ t * ⟪v t,e⟫ ∂μ :=
      timeIntegral_smul_inner v hχ.continuous.continuousOn e
    rw [he,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [smoothGraph_fst_ae T φ] with t ht
    change (z : Graph T H).fst t = χ t • e at ht
    rw [ht,real_inner_smul_right]
  have hParts := H1_inner_time_parts hT w z
  change ⟪v,(z : Graph T H).fst⟫ + ⟪u,(z : Graph T H).snd⟫ =
    ⟪trace hT w (rightEndpoint hT.le),trace hT z (rightEndpoint hT.le)⟫ -
    ⟪trace hT w (leftEndpoint hT.le),trace hT z (leftEndpoint hT.le)⟫ at hParts
  rw [hA,hB,h₀,hEnd,inner_zero_right,zero_sub] at hParts
  have hb := congrArg (fun y : H => ⟪y,e⟫) hBoundary
  change ⟪A+B+x,e⟫ = ⟪0,e⟫ at hb
  simp only [inner_add_left,inner_zero_left] at hb
  linarith only [hParts,hb]

end ChaplyginBlowup.TimeSobolev
