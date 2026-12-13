import ChaplyginBlowup.AcousticSources
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The tails of the spatial cutoff tend to zero in L², L¹ₜL²ₓ, and `LE*`. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem l2_root {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (F : α → E) (μ : Measure α) :
    eLpNorm F 2 μ = (∫⁻ x, ‖F x‖ₑ^2 ∂μ)^((2:ℝ)⁻¹) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num

theorem l2_tendsto_dominated {α E H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {μ : Measure α} {D : α → H} {F : ℕ → α → E} {f : α → E}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hD : eLpNorm D 2 μ ≠ ∞)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖D x‖)
    (heq : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, F n x = f x) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 (eLpNorm f 2 μ)) := by
  have hd : (∫⁻ x, ‖D x‖ₑ^2 ∂μ) ≠ ∞ := by rw [← l2_square_integral]; exact ENNReal.pow_ne_top hD
  have h := tendsto_lintegral_of_dominated_convergence' (f := fun x => ‖f x‖ₑ^2)
    (fun x => ‖D x‖ₑ^2) (fun n => (hm n).enorm.pow_const (2:ℕ))
    (fun n => (hbound n).mono fun x hx => pow_le_pow_left' (enorm_le_iff_norm_le.mpr hx) 2)
    hd (heq.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun _ hn => congrArg (fun y : E => ‖y‖ₑ^(2:ℕ)) hn.symm))
  simp_rw [l2_root]
  simpa only [Function.comp_def] using ((ENNReal.continuous_rpow_const (y := (2:ℝ)⁻¹)).tendsto _).comp h

theorem l2_vanish_dominated {α E H : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {μ : Measure α} {D : α → H} {F : ℕ → α → E}
    (hm : ∀ n, AEStronglyMeasurable (F n) μ) (hD : eLpNorm D 2 μ ≠ ∞)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖D x‖)
    (hzero : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, F n x = 0) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (𝓝 0) := by
  simpa only [eLpNorm_zero'] using l2_tendsto_dominated (f := fun _ => (0:E)) hm hD hbound hzero

theorem aemeasurable_slice_l2 {ι E : Type*} [MeasurableSpace ι] [NormedAddCommGroup E]
    {τ : Measure ι} [SFinite τ] {F : ι × Space → E} (hm : AEStronglyMeasurable F (τ.prod volume)) :
    AEMeasurable (fun t => eLpNorm (fun x => F (t,x)) 2 volume) τ := by
  simp_rw [l2_root]
  exact ((hm.enorm.pow_const (2:ℕ)).lintegral_prod_right' (ν := volume)).pow_const _

theorem ordinaryNorm_add_le {ι E : Type*} [MeasurableSpace ι] [NormedAddCommGroup E]
    {τ : Measure ι} [SFinite τ] {F G : ι × Space → E} (hf : AEStronglyMeasurable F (τ.prod volume))
    (hg : AEStronglyMeasurable G (τ.prod volume)) :
    ordinaryNorm τ (F+G) ≤ ordinaryNorm τ F + ordinaryNorm τ G := by
  rw [ordinaryNorm,ordinaryNorm,ordinaryNorm,← lintegral_add_left' (aemeasurable_slice_l2 hf) _]
  apply lintegral_mono_ae
  filter_upwards [hf.prodMk_left,hg.prodMk_left] with t hF hG
  exact eLpNorm_add_le hF hG (by norm_num)

/-- Convergence of ordinary source norms under an integrable majorant. -/
theorem ordinary_tendsto_dominated {ι E H : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {τ : Measure ι} [SFinite τ]
    {D : ι × Space → H} {F : ℕ → ι × Space → E} {f : ι × Space → E}
    (hm : ∀ n, AEStronglyMeasurable (F n) (τ.prod volume))
    (hmD : AEStronglyMeasurable D (τ.prod volume)) (hD : ordinaryNorm τ D ≠ ∞)
    (hb : ∀ n, ∀ᵐ z ∂τ.prod volume, ‖F n z‖ ≤ ‖D z‖)
    (hz : ∀ᵐ z ∂τ.prod volume, ∀ᶠ n : ℕ in atTop, F n z = f z) :
    Tendsto (fun n => ordinaryNorm τ (F n)) atTop (𝓝 (ordinaryNorm τ f)) := by
  let b (t : ι) := eLpNorm (fun x => D (t,x)) 2 volume
  have hBt : ∀ᵐ t ∂τ, b t ≠ ∞ :=
    (ae_lt_top' (aemeasurable_slice_l2 hmD) hD).mono fun _ ht => ht.ne
  have hdom (n : ℕ) : ∀ᵐ t ∂τ, ∀ᵐ x ∂volume, ‖F n (t,x)‖ ≤ ‖D (t,x)‖ :=
    Measure.ae_ae_of_ae_prod (hb n)
  have hconv : ∀ᵐ t ∂τ, Tendsto (fun n => eLpNorm (fun x => F n (t,x)) 2 volume) atTop (𝓝 (eLpNorm (fun x => f (t,x)) 2 volume)) := by
    filter_upwards [hBt,ae_all_iff.mpr (fun n => (hm n).prodMk_left),
      ae_all_iff.mpr hdom,Measure.ae_ae_of_ae_prod hz] with t ht hmt hdt hzt
    exact l2_tendsto_dominated hmt ht hdt hzt
  exact tendsto_lintegral_of_dominated_convergence' (f := fun t : ι => eLpNorm (fun x => f (t,x)) 2 volume)
    b (fun n => aemeasurable_slice_l2 (hm n)) (fun n => (hdom n).mono fun t ht => eLpNorm_mono_ae ht)
    hD hconv

theorem ordinary_vanish_dominated {ι E H : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {τ : Measure ι} [SFinite τ]
    {D : ι × Space → H} {F : ℕ → ι × Space → E}
    (hm : ∀ n, AEStronglyMeasurable (F n) (τ.prod volume))
    (hmD : AEStronglyMeasurable D (τ.prod volume)) (hD : ordinaryNorm τ D ≠ ∞)
    (hb : ∀ n, ∀ᵐ z ∂τ.prod volume, ‖F n z‖ ≤ ‖D z‖)
    (hz : ∀ᵐ z ∂τ.prod volume, ∀ᶠ n : ℕ in atTop, F n z = 0) :
    Tendsto (fun n => ordinaryNorm τ (F n)) atTop (𝓝 0) := by
  simpa only [ordinaryNorm,eLpNorm_zero',lintegral_zero] using
    ordinary_tendsto_dominated (f := fun _ => (0:E)) hm hmD hD hb hz

/-- Agreement on growing balls gives convergence of the full LE* norm under a summable majorant. -/
theorem dyadic_tendsto_inside {ι E H : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {τ : Measure ι}
    {D : ι × Space → H} {F : ℕ → ι × Space → E} {f : ι × Space → E} (hD : sourceNorm τ D ≠ ∞)
    (hb : ∀ n, ∀ᵐ z ∂τ.prod volume, ‖F n z‖ ≤ ‖D z‖)
    (hz : ∀ n : ℕ, ∀ᵐ z ∂τ.prod volume, ‖z.2‖ < (n:ℝ)+1 → F n z = f z) :
    Tendsto (fun n => sourceNorm τ (F n)) atTop (𝓝 (sourceNorm τ f)) := by
  let b (j : ℤ) := weight j * shellL2 τ D j
  let a (n : ℕ) (j : ℤ) := weight j * shellL2 τ (F n) j
  have hfin : (∫⁻ j, b j ∂(Measure.count : Measure ℤ)) ≠ ∞ := by rwa [lintegral_count]
  have hm (n : ℕ) : Measurable (a n) := measurable_of_countable _
  have hbound (n : ℕ) (j : ℤ) : a n j ≤ b j :=
    mul_le_mul_right (eLpNorm_mono_ae (ae_restrict_of_ae (s := cylinder j) (hb n))) _
  have hlim (j : ℤ) : Tendsto (fun n => a n j) atTop (𝓝 (weight j * shellL2 τ f j)) := by
    obtain ⟨N,hN⟩ := exists_nat_gt (radius (j+1))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have he : (F n) =ᵐ[(τ.prod volume).restrict (cylinder j)] f := by
      filter_upwards [ae_restrict_mem (μ := τ.prod volume) ((shell_measurable j).preimage measurable_snd),
        ae_restrict_of_ae (s := cylinder j) (hz n)] with z hs hz'
      have hr : ‖z.2‖ < radius (j+1) := hs.2
      exact hz' (by linarith [show (N:ℝ) ≤ (n:ℝ) by exact_mod_cast hn])
    exact congrArg (weight j * ·) (eLpNorm_congr_ae he).symm
  have h := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure ℤ))
    (f := fun j : ℤ => weight j * shellL2 τ f j) b hm (fun n => Eventually.of_forall (hbound n)) hfin (Eventually.of_forall hlim)
  simpa only [lintegral_count,sourceNorm,a] using h

theorem dyadic_vanish_outside {ι E H : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup E] [NormedAddCommGroup H] {τ : Measure ι}
    {D : ι × Space → H} {F : ℕ → ι × Space → E} (hD : sourceNorm τ D ≠ ∞)
    (hb : ∀ n, ∀ᵐ z ∂τ.prod volume, ‖F n z‖ ≤ ‖D z‖)
    (hz : ∀ n : ℕ, ∀ᵐ z ∂τ.prod volume, ‖z.2‖ < (n:ℝ)+1 → F n z = 0) :
    Tendsto (fun n => sourceNorm τ (F n)) atTop (𝓝 0) := by
  simpa only [sourceNorm,shellL2,eLpNorm_zero',mul_zero,tsum_zero] using
    dyadic_tendsto_inside (f := fun _ => (0:E)) hD hb hz

end ChaplyginBlowup.Acoustic
