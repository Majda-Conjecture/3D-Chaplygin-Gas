import ChaplyginBlowup.TimeSpaceOperatorField
import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform pointwise time differentiability gives the actual spatial operator derivative. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Interval Topology

namespace ChaplyginBlowup.TimeSobolev

private theorem timeTaylor_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T L s t : ℝ} {f d : ℝ → G} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hL : 0 ≤ L)
    (hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt f (d r) (Icc 0 T) r)
    (hlip : ∀ r ∈ Icc 0 T, ∀ q ∈ Icc 0 T, ‖d r - d q‖ ≤ L * ‖r - q‖) :
    ‖f s - f t - (s - t) • d t‖ ≤ (L * ‖s - t‖) * ‖s - t‖ := by
  let r (x : ℝ) := f x - f t - (x - t) • d t
  have hSub := uIcc_subset_Icc ht hs
  have hr (x : ℝ) (hx : x ∈ uIcc t s) : HasDerivWithinAt r (d x - d t) (uIcc t s) x := by
    have hxD := (hd x (hSub hx)).sub_const (f t)
    have htD := (((hasDerivAt_id x).sub_const t).smul_const (d t)).hasDerivWithinAt
      (s := Icc 0 T)
    exact (hxD.sub (by simpa only [id_eq, one_smul] using htD)).mono hSub
  have hb (x : ℝ) (hx : x ∈ uIcc t s) : ‖d x - d t‖ ≤ L * ‖s - t‖ :=
    (hlip x (hSub hx) t ht).trans (mul_le_mul_of_nonneg_left (by
      simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc hx) hL)
  have h := (convex_uIcc (𝕜 := ℝ) t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hr hb left_mem_uIcc right_mem_uIcc
  have ht₀ : r t = 0 := by simp [r]
  simpa only [ht₀, sub_zero] using h

private theorem lpTop_norm_le_of_ae {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {μ : Measure α} {u : Lp G ∞ μ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᵐ a ∂μ, ‖u a‖ ≤ C) : ‖u‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)

set_option maxHeartbeats 750000 in
/-- A uniformly Lipschitz derivative in each spatial label gives the derivative
in the operator norm of its action on spatial (L²). -/
theorem spatialCoefficient_hasDerivAt_of_uniform {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {T L t : ℝ} (ht : t ∈ Ioo 0 T) (hL : 0 ≤ L)
    (A B : ℝ → α → E →L[ℝ] F) (hA : ∀ s, MemLp (A s) ∞ μ) (hB : ∀ s, MemLp (B s) ∞ μ)
    (hDer : ∀ (s : ℝ), s ∈ Icc 0 T → ∀ a,
      HasDerivWithinAt (fun r => A r a) (B s a) (Icc 0 T) s)
    (hLip : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, ∀ a, ‖B s a - B r a‖ ≤ L * ‖s - r‖) :
    HasDerivAt (spatialCoefficient A hA) (spatialCoefficient B hB t) t := by
  let f (s : ℝ) := (hA s).toLp (A s)
  let d := (hB t).toLp (B t)
  have ht' := Ioo_subset_Icc_self ht
  have hF : HasDerivAt f d t := by
    apply HasDerivAt.of_isLittleO
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    have hLp : 0 < L + 1 := by linarith
    have hg := isOpen_Ioo.mem_nhds ht
    have hb := Metric.ball_mem_nhds t (div_pos hε hLp)
    filter_upwards [hg, hb] with s hs hsB
    have hs' := Ioo_subset_Icc_self hs
    have hNear : ‖s - t‖ ≤ ε / (L + 1) :=
      le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hsB)
    have hLe : L * ‖s - t‖ ≤ ε := calc
      _ ≤ (L + 1) * ‖s - t‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ _ := by rwa [mul_comm, ← le_div_iff₀ hLp]
    apply lpTop_norm_le_of_ae (mul_nonneg hε.le (norm_nonneg _))
    filter_upwards [Lp.coeFn_sub (f s - f t) ((s - t) • d),
      Lp.coeFn_sub (f s) (f t), Lp.coeFn_smul (s - t) d,
      (hA s).coeFn_toLp, (hA t).coeFn_toLp, (hB t).coeFn_toLp] with a he hsub hsmul hsa hta hd
    simp only [Pi.sub_apply, Pi.smul_apply] at he hsub hsmul
    change f s a = A s a at hsa
    change f t a = A t a at hta
    change d a = B t a at hd
    rw [he, hsub, hsmul, hsa, hta, hd]
    exact (timeTaylor_bound hs' ht' hL (fun r hr => hDer r hr a)
      (fun r hr v hv => hLip r hr v hv a)).trans (mul_le_mul_of_nonneg_right hLe (norm_nonneg _))
  exact (operatorFieldOnL2 μ).hasFDerivAt.comp_hasDerivAt t hF

end ChaplyginBlowup.TimeSobolev
