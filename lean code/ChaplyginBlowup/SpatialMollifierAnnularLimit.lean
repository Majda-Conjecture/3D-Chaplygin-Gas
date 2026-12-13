import ChaplyginBlowup.SpatialMollifierSourceL2
import ChaplyginBlowup.SpatialMollifierShellTruncation
import ChaplyginBlowup.DyadicSourceLimits

/-! The annular source topology is preserved by the true spatial
convolution, with a uniform bound and strong convergence. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Dyadic

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def spatialSmoothingSourceConstant : ℝ≥0∞ :=
  ENNReal.ofReal spatialSmoothingColumnConstant*(7/3 : ℝ≥0∞)

theorem spatialSmoothingSourceConstant_ne_top : spatialSmoothingSourceConstant ≠ ⊤ := by
  unfold spatialSmoothingSourceConstant
  finiteness

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem sourceNorm_le_spatial_columns {G : SpaceTime → E} (P : ℤ → SpaceTime → E)
    (hP : ∀ i, AEStronglyMeasurable (P i) volume)
    (ht : ∀ᵐ z ∂(volume : Measure SpaceTime),
      Tendsto (fun m => (∑ i ∈ shellRange m, P i) z) atTop (𝓝 (G z))) :
    sourceNorm volume G ≤ ∑' i, sourceNorm volume (P i) :=
  sourceNorm_le_of_ae_tendsto
    (fun _ => Finset.aestronglyMeasurable_sum _ fun i _ => hP i) ht
    (fun m => (sourceNorm_finsetSum_le (shellRange m) P hP).trans (ENNReal.sum_le_tsum _))

private theorem tendsto_spatial_source_sum {A : ℕ → ℤ → ℝ≥0∞} {b : ℤ → ℝ≥0∞}
    (hb : (∑' j, b j) ≠ ⊤) (hBd : ∀ n j, A n j ≤ b j)
    (hLim : ∀ j, Tendsto (fun n => A n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' j, A n j) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := (Measure.count : Measure ℤ))
    (f := fun _ => 0) b (fun n => measurable_of_countable (A n)) (fun n => Eventually.of_forall (hBd n))
    (by simpa only [lintegral_count] using hb) (Eventually.of_forall hLim)
  simpa only [lintegral_count,tsum_zero] using h

/-- Uniform annular source bound for the original pure spatial convolution. -/
theorem spatiallyMollify_sourceNorm_le (n : ℕ) {F : SpaceTime → E}
    (hF : StronglyMeasurable F) (hSource : sourceNorm volume F ≠ ⊤) :
    sourceNorm volume (spatiallyMollify n F) ≤ spatialSmoothingSourceConstant * sourceNorm volume F := by
  refine (sourceNorm_le_spatial_columns _
    (fun i => (stronglyMeasurable_spatiallyMollify n (hF.indicator (measurable_cylinder i))).aestronglyMeasurable)
    (spatiallyMollify_shellTrunc_sum_tendsto n hF hSource)).trans ?_
  unfold sourceNorm
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i => spatiallyMollify_piece_sourceNorm n i hF hSource

private theorem spatiallyMollify_piece_error_zero (i : ℤ) {F : SpaceTime → E}
    (hF : StronglyMeasurable F) (hSource : sourceNorm volume F ≠ ⊤) :
    Tendsto (fun n => sourceNorm volume (spatiallyMollify n (shellPiece i F)-shellPiece i F))
      atTop (𝓝 0) := by
  let P := shellPiece i F
  let J (n : ℕ) := spatiallyMollify n P
  let A (j : ℤ) := ENNReal.ofReal (spatialSmoothingColumnConstant*(Real.sqrt (sizeRatio i j))^3) *
    shellL2 volume F i
  let b (j : ℤ) := weight j*A j+weight j*shellL2 volume P j
  have hP : StronglyMeasurable P := hF.indicator (measurable_cylinder i)
  have hp := shellPiece_memLp hF.aestronglyMeasurable hSource i
  have hA : (∑' j, weight j*A j) ≠ ⊤ :=
    ((sum_projection_column i spatialSmoothingColumnConstant_nonneg _ A (fun _ => le_rfl)).trans_lt
      (ENNReal.mul_lt_top spatialSmoothingSourceConstant_ne_top.lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (shellL2_ne_top hSource i).lt_top))).ne
  have hb : (∑' j, b j) ≠ ⊤ := by
    unfold b
    rw [ENNReal.tsum_add]
    apply ENNReal.add_ne_top.mpr
    refine ⟨hA,?_⟩
    change sourceNorm volume (shellPiece i F) ≠ ⊤
    rw [sourceNorm_piece]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (shellL2_ne_top hSource i)
  apply tendsto_spatial_source_sum hb
  · intro n j
    change weight j * shellL2 volume (J n-P) j ≤ _
    have hJ : AEStronglyMeasurable (J n) (volume : Measure SpaceTime) :=
      (stronglyMeasurable_spatiallyMollify n hP).aestronglyMeasurable
    have hj : shellL2 volume (J n-P) j ≤ A j + shellL2 volume P j :=
      (eLpNorm_sub_le hJ.restrict hp.1.restrict (by norm_num)).trans
        (add_le_add_left (spatiallyMollify_piece_shellL2 n i j hF hSource) _)
    simpa only [b,mul_add] using mul_le_mul_right hj (weight j)
  · intro j
    have hL2 : Tendsto (fun n => eLpNorm (J n-P) 2 (volume : Measure SpaceTime)) atTop (𝓝 0) :=
      spatiallyMollify_l2_error_zero (τ := (volume : Measure ℝ)) hP hp
    have hl : Tendsto (fun n => weight j * eLpNorm (J n-P) 2 volume) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using
        ((ENNReal.continuous_const_mul (show weight j ≠ ⊤ from ENNReal.ofReal_ne_top)).tendsto 0).comp hL2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => bot_le)
    exact Eventually.of_forall fun _ => mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _

/-- Strong convergence of the actual pure spatial convolution in the
original annular source norm. The full input need only have finite LE*. -/
theorem spatiallyMollify_sourceNorm_zero {F : SpaceTime → E}
    (hF : StronglyMeasurable F) (hSource : sourceNorm volume F ≠ ⊤) :
    Tendsto (fun n => sourceNorm volume (spatiallyMollify n F-F)) atTop (𝓝 0) := by
  let P (i : ℤ) := shellPiece i F
  let D (n : ℕ) (i : ℤ) := spatiallyMollify n (P i)-P i
  let b (i : ℤ) := (spatialSmoothingSourceConstant+1)*(weight i*shellL2 volume F i)
  have hP (i : ℤ) : StronglyMeasurable (P i) := hF.indicator (measurable_cylinder i)
  have hD (n : ℕ) (i : ℤ) : AEStronglyMeasurable (D n i) volume :=
    ((stronglyMeasurable_spatiallyMollify n (hP i)).sub (hP i)).aestronglyMeasurable
  have hb : (∑' i, b i) ≠ ⊤ := by
    unfold b
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨spatialSmoothingSourceConstant_ne_top,by simp⟩) hSource
  have hMajor (n : ℕ) (i : ℤ) : sourceNorm volume (D n i) ≤ b i := by
    apply (sourceNorm_sub_le (stronglyMeasurable_spatiallyMollify n (hP i)).aestronglyMeasurable
      (hP i).aestronglyMeasurable).trans
    change sourceNorm volume (spatiallyMollify n (P i)) + sourceNorm volume (P i) ≤ b i
    rw [show P i = shellPiece i F from rfl,sourceNorm_piece]
    simpa only [b,spatialSmoothingSourceConstant,add_mul,one_mul] using
      add_le_add_left (spatiallyMollify_piece_sourceNorm n i hF hSource) (weight i*shellL2 volume F i)
  have hLim := tendsto_spatial_source_sum hb hMajor (fun i => spatiallyMollify_piece_error_zero i hF hSource)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => bot_le)
  refine Eventually.of_forall fun n => sourceNorm_le_spatial_columns (D n) (hD n) ?_
  filter_upwards [spatiallyMollify_shellTrunc_sum_tendsto n hF hSource,shellTrunc_ae_eventually F] with z hz ht
  have ht' : Tendsto (fun m => shellTrunc (shellRange m) F z) atTop (𝓝 (F z)) :=
    tendsto_const_nhds.congr' (ht.mono fun _ he => he.symm)
  have h := hz.sub ht'
  simpa only [shellTrunc_sum,D,P,Finset.sum_sub_distrib,Finset.sum_apply,Pi.sub_apply] using h

end ChaplyginBlowup.Dyadic
