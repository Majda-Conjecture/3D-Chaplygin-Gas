import ChaplyginBlowup.DyadicSourcePieces

/-! Lower semicontinuity of `LE*` under almost everywhere convergence and convergence of the convolutions of finite annular truncations. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Dyadic
open Acoustic

variable {E : Type*} [NormedAddCommGroup E]

theorem sourceNorm_piece (i : ℤ) (u : SpaceTime → E) :
    sourceNorm volume (shellPiece i u) = weight i * shellL2 volume u i := by
  unfold sourceNorm
  rw [tsum_eq_single i]
  · congr 1
    exact eLpNorm_congr_ae ((ae_restrict_mem (μ := (volume : Measure SpaceTime)) (measurable_cylinder i)).mono
      (fun z hz => indicator_of_mem hz u))
  · intro j hji
    have e : shellPiece i u =ᵐ[shellMeasure j] 0 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure SpaceTime)) (measurable_cylinder j)] with z hz
      have hnot : z ∉ cylinder i := fun hi => disjoint_left.mp (shell_disjoint hji) hz hi
      exact indicator_of_notMem hnot u
    change weight j * eLpNorm _ 2 (shellMeasure j) = 0
    rw [eLpNorm_congr_ae e,eLpNorm_zero,mul_zero]

theorem sourceNorm_sub_le {u v : SpaceTime → E} (hu : AEStronglyMeasurable u volume) (hv : AEStronglyMeasurable v volume) :
    sourceNorm volume (u-v) ≤ sourceNorm volume u + sourceNorm volume v := by
  unfold sourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← mul_add]
  exact mul_le_mul_right (eLpNorm_sub_le hu.restrict hv.restrict (by norm_num)) _

theorem sourceNorm_finsetSum_le (s : Finset ℤ) (f : ℤ → SpaceTime → E) (hm : ∀ i, AEStronglyMeasurable (f i) volume) :
    sourceNorm volume (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sourceNorm volume (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sourceNorm,shellL2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (sourceNorm_add_le (hm i) (Finset.aestronglyMeasurable_sum s (fun j _ => hm j))).trans (by gcongr)

theorem sourceNorm_le_of_ae_tendsto {f : ℕ → SpaceTime → E} {u : SpaceTime → E} {b : ℝ≥0∞}
    (hm : ∀ n, AEStronglyMeasurable (f n) volume)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => f n z) atTop (𝓝 (u z)))
    (hb : ∀ n, sourceNorm volume (f n) ≤ b) : sourceNorm volume u ≤ b := by
  let Z (n : ℕ) (i : ℤ) := shellL2 volume (f n) i
  have h (i : ℤ) : weight i * shellL2 volume u i ≤ atTop.liminf (fun n => weight i * Z n i) := by
    have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (μ := shellMeasure i)
      (fun n => (hm n).restrict) u (ae_restrict_of_ae ht)
    have mul : Monotone (fun x : ℝ≥0∞ => weight i*x) := fun _ _ h => mul_le_mul_right h _
    exact (mul hlim).trans_eq (mul.map_liminf_of_continuousAt (fun n => Z n i)
      (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt)
  calc
    _ = ∫⁻ i, weight i*shellL2 volume u i ∂Measure.count := (lintegral_count _).symm
    _ ≤ ∫⁻ i, atTop.liminf (fun n => weight i*Z n i) ∂Measure.count := lintegral_mono h
    _ ≤ atTop.liminf (fun n => ∫⁻ i, weight i*Z n i ∂Measure.count) :=
      lintegral_liminf_le (fun _ => measurable_of_countable _)
    _ ≤ b := liminf_le_of_frequently_le' (.of_forall fun n => by rw [lintegral_count]; exact hb n)

variable [NormedSpace ℝ E]

theorem mollify_shellTrunc (s : Finset ℤ) (n : ℕ) {u : SpaceTime → E} (hu : LocallyIntegrable u volume) :
    mollify (smoothingKernel n) (shellTrunc s u) = ∑ i ∈ s, mollify (smoothingKernel n) (shellPiece i u) := by
  rw [shellTrunc_sum]
  funext z
  change (∫ w, smoothingKernel n (z-w) • (∑ i ∈ s, shellPiece i u) w) = _
  simp only [Finset.sum_apply,Finset.smul_sum]
  apply integral_finsetSum
  intro i _
  exact mollify_integrable (smoothingKernel_properties n).1.continuous (smoothingKernel_properties n).2.1
    (hu.indicator (measurable_cylinder i)) z

theorem mollify_trunc_tendsto (n : ℕ) {u : SpaceTime → E} (hu : LocallyIntegrable u volume) (z : SpaceTime) :
    Tendsto (fun m => mollify (smoothingKernel n) (shellTrunc (shellRange m) u) z) atTop
      (𝓝 (mollify (smoothingKernel n) u z)) := by
  let κ := smoothingKernel n
  change Tendsto (fun m => ∫ w, κ (z-w) • shellTrunc (shellRange m) u w) atTop (𝓝 (∫ w, κ (z-w) • u w))
  have hκ := (smoothingKernel_properties n).1.continuous
  have hK := (smoothingKernel_properties n).2.1
  apply tendsto_integral_of_dominated_convergence (fun w => ‖κ (z-w) • u w‖)
  · intro m
    exact (mollify_integrable hκ hK (hu.indicator (measurable_shellUnion _)) z).1
  · exact (mollify_integrable hκ hK hu z).norm
  · intro m
    exact Eventually.of_forall fun w => by by_cases h : w ∈ shellUnion (shellRange m) <;> simp [shellTrunc,h]
  · filter_upwards [shellTrunc_ae_eventually u] with w hw
    exact tendsto_const_nhds.congr' (hw.mono (fun m h => congrArg (fun e => κ (z-w) • e) h.symm))

end ChaplyginBlowup.Dyadic
