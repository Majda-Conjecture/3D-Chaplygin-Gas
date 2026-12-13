import ChaplyginBlowup.Hardy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Apply the existing three-dimensional Hardy inequality to a smooth
residual tending to zero, by cutting off in its value. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Hardy

open Helmholtz

private def truncateSmallValues (s : ℝ) : ℝ := s*Real.smoothTransition (s^2-1)

private theorem truncateSmallValues_smooth : ContDiff ℝ ∞ truncateSmallValues :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

private theorem truncateSmallValues_zero {s : ℝ} (hs : |s| ≤ 1) : truncateSmallValues s = 0 := by
  have h := pow_le_pow_left₀ (abs_nonneg s) hs 2
  rw [sq_abs] at h
  rw [truncateSmallValues,Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]

private theorem truncateSmallValues_eq {s : ℝ} (hs : 2 ≤ |s|) : truncateSmallValues s = s := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hs 2
  rw [sq_abs] at h
  rw [truncateSmallValues,Real.smoothTransition.one_of_one_le (by linarith),mul_one]

private theorem exists_truncateSmallValues_deriv_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s, |deriv truncateSmallValues s| ≤ K := by
  let C := Set.Icc (-2:ℝ) 2
  have hc : Continuous (deriv truncateSmallValues) :=
    (truncateSmallValues_smooth.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by simp)).continuous_deriv_one
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image (f := fun s : ℝ => |deriv truncateSmallValues s|)
    hc.abs.continuousOn
  refine ⟨max 1 A,le_max_left _ _,fun s => ?_⟩
  by_cases hs : s ∈ C
  · exact (hA ⟨s,hs,rfl⟩).trans (le_max_right _ _)
  · have hS : 1 < s^2-1 := by
      change ¬ ((-2:ℝ) ≤ s ∧ s ≤ 2) at hs
      rcases not_and_or.mp hs with ht | ht
      · have hh : s < -2 := lt_of_not_ge ht
        nlinarith [mul_nonneg (by linarith : 0 ≤ -s-2) (by linarith : 0 ≤ -s+2)]
      · have hh : 2 < s := lt_of_not_ge ht
        nlinarith [mul_nonneg (by linarith : 0 ≤ s-2) (by linarith : 0 ≤ s+2)]
    have hOpen : IsOpen {t : ℝ | 1 < t^2-1} :=
      isOpen_lt continuous_const ((continuous_id.pow 2).sub continuous_const)
    have he : truncateSmallValues =ᶠ[𝓝 s] id := by
      filter_upwards [hOpen.mem_nhds hS] with t ht
      rw [truncateSmallValues,Real.smoothTransition.one_of_one_le (le_of_lt ht),mul_one,id_eq]
    rw [he.deriv_eq,deriv_id,abs_one]
    exact le_max_left _ _

set_option maxHeartbeats 12000000 in
theorem exists_decay_hardy_constant :
    ∃ C : ℝ≥0, ∀ {e : Space → ℝ}, ContDiff ℝ ∞ e →
      Tendsto e (cocompact Space) (𝓝 0) →
      eLpNorm (fun x => e x/‖x‖) 2 volume ≤ (C:ℝ≥0∞)*eLpNorm (gradient e) 2 volume := by
  obtain ⟨K,hK,hKb⟩ := exists_truncateSmallValues_deriv_bound
  let C : ℝ≥0 := ⟨2*K,mul_nonneg (by norm_num) (zero_le_one.trans hK)⟩
  refine ⟨C,?_⟩
  intro e he hDecay
  let a (n : ℕ) : ℝ := (n:ℝ)+1
  have hpos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  let f (n : ℕ) (x : Space) : ℝ := (a n)⁻¹*truncateSmallValues (a n*e x)
  have hf (n : ℕ) : ContDiff ℝ ∞ (f n) := by
    have hE : ContDiff ℝ ∞ (fun x => a n*e x) := contDiff_const.mul he
    exact contDiff_const.mul (truncateSmallValues_smooth.comp hE)
  have hKf (n : ℕ) : HasCompactSupport (f n) := by
    obtain ⟨S,hS,hSr⟩ := mem_cocompact.mp
      (hDecay (Metric.ball_mem_nhds (0:ℝ) (inv_pos.mpr (hpos n))))
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ hS.isClosed
    intro x hx
    by_contra hn
    have hv := hSr hn
    change e x ∈ Metric.ball 0 (a n)⁻¹ at hv
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hv
    have hProd : |a n*e x| ≤ 1 := by
      rw [abs_mul,abs_of_pos (hpos n),mul_comm]
      have hs' : |e x| ≤ 1/a n := by simpa only [one_div] using hv.le
      exact (le_div_iff₀ (hpos n)).mp hs'
    exact hx (by simp only [f,truncateSmallValues_zero hProd,mul_zero])
  let F (n : ℕ) : ScalarTest := ⟨f n,hf n,hKf n,fun _ _ => trivial⟩
  have hG (n : ℕ) (x : Space) :
      gradient (F n) x = deriv truncateSmallValues (a n*e x) • gradient e x := by
    have he' := (he.differentiable (by simp) x).hasFDerivAt.const_mul (a n)
    have hφ := (truncateSmallValues_smooth.differentiable (by simp) (a n*e x)).hasDerivAt
    have hDer := (hφ.comp_hasFDerivAt x he').const_mul ((a n)⁻¹)
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left,real_inner_smul_left,inner_gradient_left]
    change fderiv ℝ (f n) x y = _
    have hD : fderiv ℝ (f n) x =
        (a n)⁻¹ • deriv truncateSmallValues (a n*e x) • a n • fderiv ℝ e x := hDer.fderiv
    rw [hD]
    simp only [smul_apply,smul_eq_mul]
    field_simp [(hpos n).ne'] <;> ring
  have hNorm (n : ℕ) :
      eLpNorm (gradient (F n)) 2 volume ≤ ENNReal.ofReal K*eLpNorm (gradient e) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    filter_upwards with x
    rw [hG,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hKb _) (norm_nonneg _)
  have hBound (n : ℕ) :
      eLpNorm (fun x => F n x/‖x‖) 2 volume ≤ (C:ℝ≥0∞)*eLpNorm (gradient e) 2 volume := by
    refine (test_hardy (F n)).trans ?_
    rw [show (C:ℝ≥0∞) = 2*ENNReal.ofReal K by
      rw [← (show ENNReal.ofReal (C:ℝ) = (C:ℝ≥0∞) from ENNReal.ofReal_coe_nnreal)]
      change ENNReal.ofReal (2*K) = _
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat 2],mul_assoc]
    exact mul_le_mul' le_rfl (hNorm n)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter ℕ))
    (f := fun n x => F n x/‖x‖) (Eventually.of_forall hBound)
    (fun n => ((F n).continuous.aemeasurable.div continuous_norm.aemeasurable).aestronglyMeasurable)
  filter_upwards with x
  have hEq : ∀ᶠ n : ℕ in atTop, F n x = e x := by
    by_cases hz : e x = 0
    · exact Eventually.of_forall fun n => by
        change f n x = e x
        simp [f,hz,truncateSmallValues]
    · obtain ⟨N,hN⟩ := exists_nat_gt (2/|e x|)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : (N:ℝ) ≤ a n := (Nat.cast_le.mpr hn).trans (by dsimp [a]; linarith)
      have hlarge : 2 ≤ |a n*e x| := by
        rw [abs_mul,abs_of_pos (hpos n)]
        exact (div_le_iff₀ (abs_pos.mpr hz)).1 (hN.le.trans hn')
      change (a n)⁻¹*truncateSmallValues (a n*e x) = e x
      rw [truncateSmallValues_eq hlarge,← mul_assoc,inv_mul_cancel₀ (hpos n).ne',one_mul]
  exact tendsto_const_nhds.congr' (hEq.mono fun n hn => (congrArg (fun r : ℝ => r/‖x‖) hn).symm)


theorem exists_decay_hardy_multiplier_constant :
    ∃ C : ℝ≥0, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {e : Space → ℝ} {A : Space → E} {K : ℝ},
      ContDiff ℝ ∞ e → Tendsto e (cocompact Space) (𝓝 0) →
      (∀ x ≠ (0:Space), ‖A x‖ ≤ K/‖x‖) →
      eLpNorm (fun x => e x • A x) 2 volume ≤
        ENNReal.ofReal K*(C:ℝ≥0∞)*eLpNorm (gradient e) 2 volume := by
  obtain ⟨C,hC⟩ := exists_decay_hardy_constant
  refine ⟨C,?_⟩
  intro E _ _ e A K he hDecay hA
  have hN : eLpNorm (fun x => e x • A x) 2 volume ≤
      ENNReal.ofReal K*eLpNorm (fun x => e x/‖x‖) 2 volume := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul _ 2
    filter_upwards [volume.ae_ne (0:Space)] with x hx
    rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_norm]
    exact (mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg _)).trans_eq (by ring)
  exact hN.trans (by rw [mul_assoc]; exact mul_le_mul' le_rfl (hC he hDecay))

end ChaplyginBlowup.Hardy
