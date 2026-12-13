import ChaplyginBlowup.AcousticDensityEnvelope
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! A radial derivative envelope controls the genuine C₀ uniform norm
used for the endpoint of the reference solution. -/

noncomputable section

open Set Filter MeasureTheory Bornology
open scoped ContDiff Topology ZeroAtInfty

namespace ChaplyginBlowup

set_option maxHeartbeats 3200000 in
theorem c0_norm_le_radialEnvelope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (u : C₀(Space,E)) (hu : ContDiff ℝ 1 (u : Space → E)) {B : ℝ → ℝ}
    (hB : IntegrableOn B (Ioi 0)) (hB₀ : ∀ s, 0 ≤ B s)
    (hEnv : ∀ x, ‖fderiv ℝ (u : Space → E) x‖ ≤ B ‖x‖) :
    ‖u‖ ≤ ∫ s in Ioi (0:ℝ), B s := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (integral_nonneg hB₀)).2
  intro x
  change ‖u x‖ ≤ _
  let r := ‖x‖
  obtain ⟨e,he,hxe⟩ : ∃ e : Space, ‖e‖ = 1 ∧ r • e = x := by
    by_cases hx : x = 0
    · exact ⟨axis 0,by simp [axis,PiLp.norm_single],by simp [r,hx]⟩
    · have hr : 0 < r := norm_pos_iff.mpr hx
      refine ⟨r⁻¹ • x,?_,?_⟩
      · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le]
        exact inv_mul_cancel₀ hr.ne'
      · rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  let f (s : ℝ) := u (s • e)
  let D (s : ℝ) := fderiv ℝ (u : Space → E) (s • e) e
  have hD (s : ℝ) : HasDerivAt f (D s) s := by
    have hs : HasDerivAt (fun a : ℝ => a • e) e s := by
      simpa only [one_smul] using (hasDerivAt_id' s).smul_const e
    exact ((hu.differentiable one_ne_zero (s • e)).hasFDerivAt).comp_hasDerivAt s hs
  have hCont : Continuous D :=
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  have hNorm (s : ℝ) : ‖s • e‖ = ‖s‖ := by rw [norm_smul,he,mul_one]
  have hRay : Tendsto (fun s : ℝ => s • e) atTop (cocompact Space) := by
    rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop).congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun s hs => by
        change s = ‖s • e‖
        rw [hNorm,Real.norm_of_nonneg hs])
  have hLim : Tendsto (fun s => ‖f s-f r‖) atTop (𝓝 ‖u x‖) := by
    have hF : Tendsto f atTop (𝓝 0) := (zero_at_infty u).comp hRay
    simpa only [zero_sub,norm_neg,f,hxe] using (hF.sub tendsto_const_nhds).norm
  apply le_of_tendsto hLim
  filter_upwards [eventually_ge_atTop r] with R hR
  have hSub : Ioc r R ⊆ Ioi 0 := fun _ hs => (norm_nonneg x).trans_lt hs.1
  have hFTC : (∫ s in r..R, D s) = f R - f r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s) (hCont.intervalIntegrable _ _)
  rw [← hFTC]
  calc
    _ ≤ ∫ s in r..R, ‖D s‖ := intervalIntegral.norm_integral_le_integral_norm hR
    _ = ∫ s in Ioc r R, ‖D s‖ := intervalIntegral.integral_of_le hR
    _ ≤ ∫ s in Ioc r R, B s := by
      apply integral_mono_ae
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hCont.norm.intervalIntegrable _ _)
      · exact hB.mono_set hSub
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := r) (b := R))]
        with s hs
      have hs₀ : 0 ≤ s := (hSub hs).le
      calc
        _ ≤ ‖fderiv ℝ (u : Space → E) (s • e)‖ * ‖e‖ := (fderiv ℝ (u : Space → E) (s • e)).le_opNorm e
        _ ≤ B s := by simpa only [he,mul_one,hNorm,Real.norm_of_nonneg hs₀] using hEnv (s • e)
    _ ≤ _ := setIntegral_mono_set hB (Eventually.of_forall hB₀) (Eventually.of_forall hSub)

/-- Once all the exact approximating solutions cover the same closed interval,
the summable radial derivative controls give a genuine C₀ endpoint curve. -/
theorem exists_endpointCurve_of_radial_increments {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ}
    (U : ℕ → C(Icc (0:ℝ) T,C₀(Space,E))) (B : ℕ → ℝ → ℝ)
    (hB : ∀ n, IntegrableOn (B n) (Ioi 0))
    (hB₀ : ∀ n s, 0 ≤ B n s)
    (hSum : Summable (fun n => ∫ s in Ioi (0:ℝ), B n s))
    (hSmooth : ∀ n t, ContDiff ℝ 1 (fun x => U (n+1) t x - U n t x))
    (hGrad : ∀ n t x, ‖fderiv ℝ (fun y => U (n+1) t y - U n t y) x‖ ≤ B n ‖x‖) :
    ∃ Z : C(Icc (0:ℝ) T,C₀(Space,E)), Tendsto U atTop (𝓝 Z) ∧
      ‖Z - U 0‖ ≤ ∑' n, ∫ s in Ioi (0:ℝ), B n s := by
  let Δ (n : ℕ) := U (n+1) - U n
  let b (n : ℕ) := ∫ s in Ioi (0:ℝ), B n s
  have hb₀ (n : ℕ) : 0 ≤ b n := integral_nonneg (hB₀ n)
  have hΔ (n : ℕ) : ‖Δ n‖ ≤ b n := by
    apply (ContinuousMap.norm_le _ (hb₀ n)).2
    intro t
    change ‖U (n+1) t - U n t‖ ≤ _
    exact c0_norm_le_radialEnvelope _ (hSmooth n t) (hB n) (hB₀ n) (hGrad n t)
  have hNorm : Summable (fun n => ‖Δ n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hΔ hSum
  have hSeries : Summable Δ := hNorm.of_norm
  let Z := U 0 + ∑' n, Δ n
  have hTel (n : ℕ) : (∑ i ∈ Finset.range n, Δ i) = U n-U 0 := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [Finset.sum_range_succ,hn]
      dsimp only [Δ]
      abel
  have hLim : Tendsto U atTop (𝓝 Z) := by
    have h := (tendsto_const_nhds (x := U 0)).add hSeries.hasSum.tendsto_sum_nat
    refine h.congr' (Eventually.of_forall fun n => ?_)
    rw [hTel]
    abel
  have hDist : Z-U 0 = ∑' n, Δ n := add_sub_cancel_left ..
  refine ⟨Z,hLim,?_⟩
  rw [hDist]
  exact (norm_tsum_le_tsum_norm hNorm).trans (hNorm.tsum_le_tsum hΔ hSum)

end ChaplyginBlowup
