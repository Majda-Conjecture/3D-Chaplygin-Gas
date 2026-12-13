import ChaplyginBlowup.TimeSobolevSpace
import ChaplyginBlowup.HilbertL2Dominated

/-! Time integration of continuous Hilbert-space paths on a finite slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : ℝ}

def continuousTimeL2 {f : ℝ → H} (hf : ContinuousOn f (Icc 0 T)) : TimeL2 T H :=
  (memLp_of_continuousOn hf).toLp f

omit [InnerProductSpace ℝ H] in
theorem continuousTimeL2_ae {f : ℝ → H} (hf : ContinuousOn f (Icc 0 T)) :
    (continuousTimeL2 hf : ℝ → H) =ᵐ[timeMeasure T] f :=
  MemLp.coeFn_toLp (memLp_of_continuousOn hf)

theorem continuousTimeL2_comp {f : ℝ → H} (hf : ContinuousOn f (Icc 0 T))
    (M : H →L[ℝ] H) :
    continuousTimeL2 (M.continuous.comp_continuousOn hf) =
      M.compLpL 2 (timeMeasure T) (continuousTimeL2 hf) := by
  apply Lp.ext
  filter_upwards [continuousTimeL2_ae hf,continuousTimeL2_ae (M.continuous.comp_continuousOn hf),
    M.coeFn_compLpL (μ := timeMeasure T) (continuousTimeL2 hf)] with t h₁ h₂ h₃
  exact h₂.trans ((congrArg M h₁).symm.trans h₃.symm)

theorem continuousTimeL2_norm_le {f : ℝ → H} (hf : ContinuousOn f (Icc 0 T))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ t ∈ Icc 0 T, ‖f t‖ ≤ C) :
    ‖continuousTimeL2 hf‖ ≤ (measureUnivNNReal (timeMeasure T) : ℝ) ^ (1 / 2 : ℝ) * C := by
  let _ : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure,Real.volume_Ioc]⟩
  have h := Lp.norm_le_of_ae_bound (p := 2) (f := continuousTimeL2 hf) hC (by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T)),
      continuousTimeL2_ae hf] with t ht hx
    rw [hx]
    exact hB t (Ioc_subset_Icc_self ht))
  convert h using 1
  norm_num

theorem continuousTimeL2_inner {f g : ℝ → H}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T)) :
    ⟪continuousTimeL2 hf, continuousTimeL2 hg⟫ =
      ∫ t, ⟪f t,g t⟫ ∂timeMeasure T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [continuousTimeL2_ae hf,continuousTimeL2_ae hg] with t hf' hg'
  rw [hf',hg']

set_option maxHeartbeats 2200000 in
/-- Uniformly bounded continuous approximations converge strongly in time L²
if they converge pointwise on the slab. The limit only needs to be measurable. -/
theorem exists_continuousTimeL2_limit_of_bounded {f : ℕ → ℝ → H} {g : ℝ → H}
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    {C : ℝ} (hb : ∀ n t, t ∈ Icc 0 T → ‖f n t‖ ≤ C)
    (hlim : ∀ t ∈ Icc 0 T, Tendsto (fun n => f n t) atTop (𝓝 (g t))) :
    ∃ y : TimeL2 T H, (y : ℝ → H) =ᵐ[timeMeasure T] g ∧
      Tendsto (fun n => continuousTimeL2 (hf n)) atTop (𝓝 y) := by
  let μ := timeMeasure T
  let _ : IsFiniteMeasure μ := ⟨by simp [μ,timeMeasure,Real.volume_Ioc]⟩
  have hMem : ∀ᵐ t ∂μ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hMeas : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (memLp_of_continuousOn (hf n)).1)
      (hMem.mono hlim)
  have hg (t : ℝ) (ht : t ∈ Icc 0 T) : ‖g t‖ ≤ C :=
    le_of_tendsto (hlim t ht).norm (Eventually.of_forall fun n => hb n t ht)
  have hgLp : MemLp g 2 μ := MemLp.of_bound hMeas C (hMem.mono hg)
  let y := hgLp.toLp g
  have hy : (y : ℝ → H) =ᵐ[μ] g := hgLp.coeFn_toLp
  let w (n : ℕ) := continuousTimeL2 (hf n) - y
  have hAE (n : ℕ) : (w n : ℝ → H) =ᵐ[μ] fun t => f n t - g t := by
    filter_upwards [Lp.coeFn_sub (continuousTimeL2 (hf n)) y,continuousTimeL2_ae (hf n),hy]
      with t ht hft hgt
    exact ht.trans (congrArg₂ (· - ·) hft hgt)
  refine ⟨y,hy,?_⟩
  have h := tendsto_hilbertL2_zero_of_dominated w (fun _ => (2*C) ^ 2) (integrable_const _) (fun n => by
    filter_upwards [hMem,hAE n] with t ht heq
    rw [heq]
    have hn : ‖f n t - g t‖ ≤ 2*C :=
      (norm_sub_le ..).trans ((add_le_add (hb n t ht) (hg t ht)).trans_eq (by ring))
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2) (by
    filter_upwards [hMem,ae_all_iff.mpr hAE] with t ht heq
    have hn : Tendsto (fun n => f n t - g t) atTop (𝓝 (0 : H)) := by
      simpa only [sub_self] using (hlim t ht).sub_const (g t)
    exact hn.congr' (Eventually.of_forall fun n => (heq n).symm))
  simpa only [w,sub_add_cancel,zero_add] using h.add (tendsto_const_nhds (x := y))

end ChaplyginBlowup.TimeSobolev
