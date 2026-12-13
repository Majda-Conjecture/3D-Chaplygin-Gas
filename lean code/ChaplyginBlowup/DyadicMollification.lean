import ChaplyginBlowup.DyadicMollifierBound
import ChaplyginBlowup.DyadicSourceLocal
import ChaplyginBlowup.DyadicSourceLimits

/-! Spacetime convolution is uniformly bounded in `LE*` and converges strongly to the identity on measurable sources of finite `LE*` norm. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Dyadic
open Acoustic

private theorem tsum_vanish {a : ℕ → ℤ → ℝ≥0∞} {b : ℤ → ℝ≥0∞} (hb : (∑' j, b j) ≠ ⊤)
    (hab : ∀ n j, a n j ≤ b j) (ha : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j, a n j) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure ℤ))
    (f := fun _ => 0) b (fun n => measurable_of_countable (a n)) (fun n => Eventually.of_forall (hab n))
    (by simpa only [lintegral_count] using hb) (Eventually.of_forall ha)
  simpa only [lintegral_count,tsum_zero] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem sourceNorm_le_columns {u : SpaceTime → E} (v : ℤ → SpaceTime → E)
    (hm : ∀ i, AEStronglyMeasurable (v i) volume)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun m => (∑ i ∈ shellRange m, v i) z) atTop (𝓝 (u z))) :
    sourceNorm volume u ≤ ∑' i, sourceNorm volume (v i) :=
  sourceNorm_le_of_ae_tendsto (fun m => Finset.aestronglyMeasurable_sum _ (fun i _ => hm i)) ht
    (fun m => (sourceNorm_finsetSum_le _ v hm).trans (ENNReal.sum_le_tsum _))

def smoothingSourceConstant : ℝ≥0∞ := ENNReal.ofReal smoothingColumnConstant * (7/3 : ℝ≥0∞)
theorem smoothingSourceConstant_ne_top : smoothingSourceConstant ≠ ⊤ := by unfold smoothingSourceConstant; finiteness

private theorem piece_meas (n : ℕ) (i : ℤ) {u : SpaceTime → E} (h : LocallyIntegrable u volume) :
    AEStronglyMeasurable (mollify (smoothingKernel n) (shellPiece i u)) volume :=
  (smooth_mollify (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1
    (h.indicator (measurable_cylinder i))).continuous.aestronglyMeasurable

theorem mollify_sourceNorm_le (n : ℕ) {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume)
    (h : sourceNorm volume u ≠ ⊤) :
    sourceNorm volume (mollify (smoothingKernel n) u) ≤ smoothingSourceConstant * sourceNorm volume u := by
  have hl := locallyIntegrable_of_sourceNorm hm h
  have ht (z : SpaceTime) := mollify_trunc_tendsto n hl z
  simp_rw [mollify_shellTrunc _ n hl] at ht
  refine (sourceNorm_le_columns _ (fun i => piece_meas n i hl) (Eventually.of_forall ht)).trans ?_
  unfold sourceNorm
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i => mollify_piece_sourceNorm n i hm h)

variable [CompleteSpace E]

theorem mollify_piece_error_zero (i : ℤ) {u : SpaceTime → E}
    (hm : AEStronglyMeasurable u volume) (h : sourceNorm volume u ≠ ⊤) :
    Tendsto (fun n => sourceNorm volume (mollify (smoothingKernel n) (shellPiece i u)-shellPiece i u)) atTop (𝓝 0) := by
  let P := shellPiece i u
  let J (n : ℕ) := mollify (smoothingKernel n) P
  let A (j : ℤ) := ENNReal.ofReal (smoothingColumnConstant*(Real.sqrt (sizeRatio i j))^3) * shellL2 volume u i
  let b (j : ℤ) := weight j*A j+weight j*shellL2 volume P j
  have hp := shellPiece_memLp hm h i
  have hA : (∑' j, weight j*A j) ≠ ⊤ :=
    ((sum_projection_column i smoothingColumnConstant_pos.le _ A (fun _ => le_rfl)).trans_lt
      (ENNReal.mul_lt_top smoothingSourceConstant_ne_top.lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (shellL2_ne_top h i).lt_top))).ne
  have hb : (∑' j, b j) ≠ ⊤ := by
    unfold b
    rw [ENNReal.tsum_add]
    apply ENNReal.add_ne_top.mpr
    refine ⟨hA,?_⟩
    change sourceNorm volume (shellPiece i u) ≠ ⊤
    rw [sourceNorm_piece]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (shellL2_ne_top h i)
  apply tsum_vanish hb
  · intro n j
    change weight j * shellL2 volume (J n-P) j ≤ _
    have hJ := piece_meas n i (locallyIntegrable_of_sourceNorm hm h)
    have hj : shellL2 volume (J n-P) j ≤ A j + shellL2 volume P j :=
      (eLpNorm_sub_le hJ.restrict hp.1.restrict (by norm_num)).trans
        (add_le_add_left (mollify_piece_shellL2 n i j hm h) _)
    simpa only [b,mul_add] using mul_le_mul_right hj (weight j)
  · intro j
    have hl : Tendsto (fun n => weight j * eLpNorm (J n-P) 2 volume) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero,J,P,Pi.sub_def] using
        ((ENNReal.continuous_const_mul (show weight j ≠ ⊤ from ENNReal.ofReal_ne_top)).tendsto 0).comp (mollify_l2_zero hp)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl (Eventually.of_forall fun _ => bot_le)
    exact Eventually.of_forall fun _ => mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _

theorem mollify_sourceNorm_zero {u : SpaceTime → E} (hm : AEStronglyMeasurable u volume)
    (h : sourceNorm volume u ≠ ⊤) :
    Tendsto (fun n => sourceNorm volume (mollify (smoothingKernel n) u-u)) atTop (𝓝 0) := by
  let P (i : ℤ) := shellPiece i u
  let D (n : ℕ) (i : ℤ) := mollify (smoothingKernel n) (P i)-P i
  let b (i : ℤ) := (smoothingSourceConstant+1)*(weight i*shellL2 volume u i)
  have hl := locallyIntegrable_of_sourceNorm hm h
  have hD (n : ℕ) (i : ℤ) : AEStronglyMeasurable (D n i) volume :=
    (piece_meas n i hl).sub (hm.indicator (measurable_cylinder i))
  have hb : (∑' i, b i) ≠ ⊤ := by
    unfold b
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨smoothingSourceConstant_ne_top,by simp⟩) h
  have major (n : ℕ) (i : ℤ) : sourceNorm volume (D n i) ≤ b i := by
    apply (sourceNorm_sub_le (piece_meas n i hl) (hm.indicator (measurable_cylinder i))).trans
    change sourceNorm volume (mollify (smoothingKernel n) (shellPiece i u)) + sourceNorm volume (shellPiece i u) ≤ b i
    rw [sourceNorm_piece]
    simpa only [b,smoothingSourceConstant,add_mul,one_mul] using add_le_add_left (mollify_piece_sourceNorm n i hm h) (weight i*shellL2 volume u i)
  have limit := tsum_vanish hb major (fun i => mollify_piece_error_zero i hm h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit (Eventually.of_forall fun _ => bot_le)
  refine Eventually.of_forall fun n => sourceNorm_le_columns (D n) (hD n) ?_
  filter_upwards [shellTrunc_ae_eventually u] with z hz
  have ht : Tendsto (fun m => shellTrunc (shellRange m) u z) atTop (𝓝 (u z)) :=
    tendsto_const_nhds.congr' (hz.mono fun _ e => e.symm)
  have hd := (mollify_trunc_tendsto n hl z).sub ht
  simp_rw [mollify_shellTrunc _ n hl] at hd
  simpa only [shellTrunc_sum,D,P,Finset.sum_sub_distrib,Pi.sub_apply] using hd

end ChaplyginBlowup.Dyadic
