import ChaplyginBlowup.SpatialMollifierSourceColumn
import ChaplyginBlowup.DyadicSourceLocal
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! Finite shell truncations give the original convolution in almost every
spatial slice. The full source can have infinite joint L² norm. -/

noncomputable section

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup.Dyadic

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem spatialKernel_integrable (n : ℕ) {f : Space → E}
    (h : LocallyIntegrable f volume) (x : Space) :
    Integrable (fun y => spatialSmoothingKernel n (x-y) • f y) volume :=
  (spatialSmoothingKernel_compact n).convolutionExists_right
    (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip h (spatialSmoothingKernel_smooth n).continuous x

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem locallyIntegrable_spatial_sections {F : SpaceTime → E}
    (h : LocallyIntegrable F volume) :
    ∀ᵐ t ∂(volume : Measure ℝ), LocallyIntegrable (fun x => F (t,x)) volume := by
  let B (k : ℕ) := closedBall (0:Space) (k:ℝ)
  let I (m : ℕ) := closedBall (0:ℝ) (m:ℝ)
  have hB (m k : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ I m →
      IntegrableOn (fun x => F (t,x)) (B k) volume := by
    have hInt : Integrable F (((volume : Measure ℝ).restrict (I m)).prod
        ((volume : Measure Space).restrict (B k))) := by
      rw [Measure.prod_restrict]
      exact h.integrableOn_isCompact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    exact (ae_restrict_iff' measurableSet_closedBall).mp hInt.prod_right_ae
  filter_upwards [ae_all_iff.mpr fun m => ae_all_iff.mpr (hB m)] with t ht
  obtain ⟨m,hm⟩ := exists_nat_ge ‖t‖
  have htm : t ∈ I m := by simpa only [I,mem_closedBall,dist_zero_right] using hm
  intro x
  obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ ball (0:Space) (k:ℝ) := by simpa only [mem_ball,dist_zero_right] using hk
  exact ⟨B k, Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall,ht m k htm⟩

omit [CompleteSpace E] in
/-- Approximation by finitely many input shells inside the same fixed
spatial convolution. This limit does not smooth or truncate time. -/
theorem spatiallyMollify_shellTrunc_sum_tendsto (n : ℕ) {F : SpaceTime → E}
    (hF : StronglyMeasurable F) (hSource : sourceNorm volume F ≠ ⊤) :
    ∀ᵐ z ∂(volume : Measure SpaceTime),
      Tendsto (fun m => (∑ i ∈ shellRange m, spatiallyMollify n (shellPiece i F)) z)
        atTop (𝓝 (spatiallyMollify n F z)) := by
  classical
  let U (m : ℕ) := ∑ i ∈ shellRange m, spatiallyMollify n (shellPiece i F)
  have hU (m : ℕ) : StronglyMeasurable (U m) :=
    Finset.stronglyMeasurable_sum _ fun i _ =>
      stronglyMeasurable_spatiallyMollify n (hF.indicator (measurable_cylinder i))
  have hM := stronglyMeasurable_spatiallyMollify n hF
  have hSet : MeasurableSet {z | Tendsto (fun m => U m z) atTop (𝓝 (spatiallyMollify n F z))} := by
    have he : {z | Tendsto (fun m => U m z) atTop (𝓝 (spatiallyMollify n F z))} =
        {z | Tendsto (fun m => dist (U m z) (spatiallyMollify n F z)) atTop (𝓝 (0:ℝ))} :=
      Set.ext fun z => tendsto_iff_dist_tendsto_zero
    rw [he]
    exact measurableSet_tendsto (l := atTop) (𝓝 (0:ℝ)) (fun m => ((hU m).dist hM).measurable)
  apply (Measure.ae_prod_iff_ae_ae hSet).mpr
  filter_upwards [locallyIntegrable_spatial_sections (locallyIntegrable_of_sourceNorm hF.aestronglyMeasurable hSource),
    Measure.ae_ae_of_ae_prod (shellTrunc_ae_eventually F)] with t ht hlim
  apply Eventually.of_forall
  intro x
  let κ := spatialSmoothingKernel n
  have hi : Integrable (fun y => κ (x-y) • F (t,y)) volume := spatialKernel_integrable n ht x
  have hSum (m : ℕ) : U m (t,x) = ∫ y, κ (x-y) • shellTrunc (shellRange m) F (t,y) := by
    dsimp only [U]
    rw [Finset.sum_apply,shellTrunc_sum]
    change (∑ i ∈ shellRange m, ∫ y, κ (x-y) • shellPiece i F (t,y)) =
      ∫ y, κ (x-y) • (∑ i ∈ shellRange m, shellPiece i F) (t,y)
    simp only [Finset.sum_apply,Finset.smul_sum]
    symm
    apply integral_finsetSum
    intro i _
    exact spatialKernel_integrable n (ht.indicator (shell_measurable i)) x
  simp_rw [hSum]
  change Tendsto (fun m => ∫ y, κ (x-y) • shellTrunc (shellRange m) F (t,y)) atTop
    (𝓝 (∫ y, κ (x-y) • F (t,y)))
  apply tendsto_integral_of_dominated_convergence (fun y => ‖κ (x-y) • F (t,y)‖)
  · intro m
    exact (spatialKernel_integrable n
      (ht.indicator ((measurable_shellUnion _).preimage (measurable_const.prodMk measurable_id))) x).1
  · exact hi.norm
  · intro m
    exact Eventually.of_forall fun y => by
      by_cases hy : (t,y) ∈ shellUnion (shellRange m) <;> simp [shellTrunc,hy]
  · filter_upwards [hlim] with y hy
    exact tendsto_const_nhds.congr' (hy.mono fun m hm => congrArg (κ (x-y) • ·) hm.symm)

end ChaplyginBlowup.Dyadic
