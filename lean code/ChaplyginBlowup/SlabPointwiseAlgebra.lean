import ChaplyginBlowup.TimeBochnerWeakDerivative
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Algebra of the actual coefficient multipliers on the iterated slab space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.TimeSobolev

abbrev SlabEndomorphism (T : ℝ) := TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2

/-- Pointwise action of a matrix field on actual time and spatial slices. -/
def ActsAsSlabCoefficient {T : ℝ} (M : SlabEndomorphism T) (A : ℝ × Space → Space →L[ℝ] Space) : Prop :=
  ∀ u : TimeL2 T SpatialL2, ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space),
    M u t a = A (t, a) (u t a)

theorem slabCoefficient_congr {T : ℝ} {A B : ℝ × Space → Space →L[ℝ] Space}
    (h : ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂(volume : Measure Space), A (t,a) = B (t,a)) {M : SlabEndomorphism T}
    (hM : ActsAsSlabCoefficient M A) : ActsAsSlabCoefficient M B := by
  intro u
  filter_upwards [h, hM u] with t hAt ht
  filter_upwards [hAt, ht] with a hAa ha
  exact ha.trans (congrArg (fun C : Space →L[ℝ] Space => C (u t a)) hAa)

theorem slabCoefficient_unique {T : ℝ} {A : ℝ × Space → Space →L[ℝ] Space} {M N : SlabEndomorphism T}
    (hM : ActsAsSlabCoefficient M A) (hN : ActsAsSlabCoefficient N A) : M = N := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [hM u, hN u] with t ht ht'
  apply Lp.ext
  filter_upwards [ht, ht'] with a ha ha'
  exact ha.trans ha'.symm

theorem slabCoefficient_comp {T : ℝ} {A B : ℝ × Space → Space →L[ℝ] Space} {M N : SlabEndomorphism T}
    (hM : ActsAsSlabCoefficient M A) (hN : ActsAsSlabCoefficient N B) :
    ActsAsSlabCoefficient (M.comp N) (fun z => A z * B z) := by
  intro u
  filter_upwards [hM (N u), hN u] with t ht ht'
  filter_upwards [ht, ht'] with a ha ha'
  change M (N u) t a = A (t,a) (B (t,a) (u t a))
  exact ha.trans (congrArg (A (t,a)) ha')

theorem slabCoefficient_add {T : ℝ} {A B : ℝ × Space → Space →L[ℝ] Space} {M N : SlabEndomorphism T}
    (hM : ActsAsSlabCoefficient M A) (hN : ActsAsSlabCoefficient N B) :
    ActsAsSlabCoefficient (M + N) (fun z => A z + B z) := by
  intro u
  have hTime := Lp.coeFn_add (M u) (N u)
  filter_upwards [hM u, hN u, hTime] with t ht ht' ha
  change (M u + N u) t = M u t + N u t at ha
  change ∀ᵐ a ∂(volume : Measure Space), (M u + N u) t a = (A (t,a) + B (t,a)) (u t a)
  rw [ha]
  filter_upwards [ht, ht', Lp.coeFn_add (M u t) (N u t)] with a hma hna ha'
  change (M u t + N u t) a = M u t a + N u t a at ha'
  rw [ha', hma, hna, add_apply]

theorem slabCoefficient_sub {T : ℝ} {A B : ℝ × Space → Space →L[ℝ] Space} {M N : SlabEndomorphism T}
    (hM : ActsAsSlabCoefficient M A) (hN : ActsAsSlabCoefficient N B) :
    ActsAsSlabCoefficient (M - N) (fun z => A z - B z) := by
  intro u
  filter_upwards [hM u, hN u, Lp.coeFn_sub (M u) (N u)] with t ht ht' ha
  change (M u - N u) t = M u t - N u t at ha
  change ∀ᵐ a ∂(volume : Measure Space), (M u - N u) t a = (A (t,a) - B (t,a)) (u t a)
  rw [ha]
  filter_upwards [ht, ht', Lp.coeFn_sub (M u t) (N u t)] with a hma hna ha'
  change (M u t - N u t) a = M u t a - N u t a at ha'
  rw [ha', hma, hna, sub_apply]

set_option maxHeartbeats 850000 in
/-- A pair of actual multipliers with pointwise adjoint matrices are
adjoints in the whole slab Hilbert space. -/
theorem slabCoefficient_adjoint_eq {T : ℝ} {A : ℝ × Space → Space →L[ℝ] Space} {M N : SlabEndomorphism T}
    (hM : ActsAsSlabCoefficient M A) (hN : ActsAsSlabCoefficient N (fun z => (A z).adjoint)) :
    M.adjoint = N := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro u
  rw [adjoint_inner_left, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hM u, hN v] with t ht ht'
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht, ht'] with a ha ha'
  rw [ha, ha', adjoint_inner_left]

end ChaplyginBlowup.TimeSobolev
