import ChaplyginBlowup.SpatialMollifierShellBound
import ChaplyginBlowup.DyadicSourcePieces
import ChaplyginBlowup.L2BochnerFubini

/-! Summing the pure spatial convolution from one input shell over all output
shells uses the original spacetime annular source norm. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Convolve each actual spatial section, leaving its time coordinate fixed. -/
def spatiallyMollify (n : ℕ) (F : SpaceTime → E) (z : SpaceTime) : E :=
  spatialConvolution (spatialSmoothingKernel n) (fun x => F (z.1,x)) z.2

omit [CompleteSpace E] in
theorem stronglyMeasurable_spatiallyMollify (n : ℕ) {F : SpaceTime → E} (hF : StronglyMeasurable F) :
    StronglyMeasurable (spatiallyMollify n F) := by
  let G (p : SpaceTime × Space) := spatialSmoothingKernel n (p.1.2-p.2) • F (p.1.1,p.2)
  have hκ : Measurable (fun p : SpaceTime × Space => spatialSmoothingKernel n (p.1.2-p.2)) :=
    (spatialSmoothingKernel_smooth n).continuous.measurable.comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hG : StronglyMeasurable G := hκ.stronglyMeasurable.smul
    (hF.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hG.integral_prod_right' (ν := (volume : Measure Space))

/-- The uniform bound between two spacetime shells for a convolution
that acts only in space. -/
theorem spatiallyMollify_piece_shellL2 (n : ℕ) (i j : ℤ) {F : SpaceTime → E}
    (hF : StronglyMeasurable F) (hSource : sourceNorm volume F ≠ ⊤) :
    shellL2 volume (spatiallyMollify n (shellPiece i F)) j ≤
      ENNReal.ofReal (spatialSmoothingColumnConstant*(Real.sqrt (sizeRatio i j))^3) *
        shellL2 volume F i := by
  let G := shellPiece i F
  let M := spatiallyMollify n G
  have hG : StronglyMeasurable G := hF.indicator (measurable_cylinder i)
  have hGmem : MemLp G 2 ((volume : Measure ℝ).prod (volume : Measure Space)) :=
    shellPiece_memLp hF.aestronglyMeasurable hSource i
  apply shellL2_of_timewise (volume : Measure ℝ) (U := M) (H := F) (i := i) (j := j)
    ENNReal.ofReal_ne_top (stronglyMeasurable_spatiallyMollify n hG).aestronglyMeasurable
    hF.aestronglyMeasurable
  filter_upwards [l2Slice_ae hGmem] with t ht
  let u : HilbertSpatialL2 E := l2Slice (volume : Measure Space) G t
  have hs : ∀ᵐ x ∂volume, x ∉ shell i → u x = 0 := by
    filter_upwards [ht] with x hx hxi
    exact hx.trans (indicator_of_notMem (show (t,x) ∉ cylinder i from hxi) F)
  have hin : (fun x => F (t,x)) =ᵐ[(volume : Measure Space).restrict (shell i)] u := by
    filter_upwards [ae_restrict_of_ae (s := shell i) ht,ae_restrict_mem (μ := (volume : Measure Space))
      (shell_measurable i)] with x hx hxi
    exact (hx.trans (indicator_of_mem (show (t,x) ∈ cylinder i from hxi) F)).symm
  have hout : (fun x => M (t,x)) =ᵐ[volume] (spatialMollifier n u : Space → E) := by
    have he (x : Space) : M (t,x) = spatialConvolution (spatialSmoothingKernel n) u x := by
      change (∫ y, spatialSmoothingKernel n (x-y) • G (t,y)) =
        ∫ y, spatialSmoothingKernel n (x-y) • u y
      exact integral_congr_ae (ht.mono fun y hy => congrArg (spatialSmoothingKernel n (x-y) • ·) hy.symm)
    filter_upwards [spatialMollifier_ae_spatialConvolution n u] with x hx
    exact (he x).trans hx.symm
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (s := shell j) hout),eLpNorm_congr_ae hin]
  exact spatialMollifier_shellL2_le n i j u hs

/-- The summable uniform output bound for the actual pure spatial convolution
of one input shell on the same physical spacetime measure. -/
theorem spatiallyMollify_piece_sourceNorm (n : ℕ) (i : ℤ) {F : SpaceTime → E}
    (hF : StronglyMeasurable F) (hSource : sourceNorm volume F ≠ ⊤) :
    sourceNorm volume (spatiallyMollify n (shellPiece i F)) ≤
      ENNReal.ofReal spatialSmoothingColumnConstant*(7/3 : ℝ≥0∞)*
        (weight i*shellL2 volume F i) :=
  sum_projection_column i spatialSmoothingColumnConstant_nonneg _ _ (fun j =>
    spatiallyMollify_piece_shellL2 n i j hF hSource)

end ChaplyginBlowup.Dyadic
