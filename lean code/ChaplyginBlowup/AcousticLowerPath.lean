import ChaplyginBlowup.AcousticLowerBound
import ChaplyginBlowup.SpatialCoefficientTimeContinuity

/-! Bounds and time continuity of the actual multiplication operator for
the zeroth-order terms in the canonical acoustic system. -/

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal

namespace ChaplyginBlowup.Acoustic

theorem acousticLower_continuous {X : Type*} [TopologicalSpace X]
    {d : X → ℝ} {k : X → Space} {A : X → Space →L[ℝ] Space}
    (hd : Continuous d) (hk : Continuous k) (hA : Continuous A) :
    Continuous (fun x => acousticLower (d x) (k x) (A x)) := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  let B (y : X) := |d y - d x| + 2 * ‖k y - k x‖ + ‖A y - A x‖
  have hBc : Continuous B :=
    (((hd.sub continuous_const).abs).add ((hk.sub continuous_const).norm.const_mul 2)).add
      ((hA.sub continuous_const).norm)
  have hB₀ : B x = 0 := by simp [B]
  have hLim := hBc.tendsto x
  rw [hB₀] at hLim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hLim
  rw [acousticLower_sub]
  exact acousticLower_norm_le (d y-d x) (k y-k x) (A y-A x)

theorem acousticLower_coefficient_memLp
    {d : Space → ℝ} {k : Space → Space} {A : Space → Space →L[ℝ] Space}
    (hd : Continuous d) (hk : Continuous k) (hA : Continuous A)
    {D G V : ℝ} (hD : ∀ x, |d x| ≤ D) (hG : ∀ x, ‖k x‖ ≤ G) (hV : ∀ x, ‖A x‖ ≤ V) :
    MemLp (fun x => acousticLower (d x) (k x) (A x)) ∞ (volume : Measure Space) := by
  apply memLp_top_of_bound (acousticLower_continuous hd hk hA).aestronglyMeasurable (D+2*G+V)
  exact Eventually.of_forall fun x => (acousticLower_norm_le (d x) (k x) (A x)).trans
    (add_le_add (add_le_add (hD x) (mul_le_mul_of_nonneg_left (hG x) (by norm_num))) (hV x))

theorem acousticLower_coefficient_norm_le
    {d : Space → ℝ} {k : Space → Space} {A : Space → Space →L[ℝ] Space}
    (h : MemLp (fun x => acousticLower (d x) (k x) (A x)) ∞ (volume : Measure Space))
    {D G V : ℝ} (hD : ∀ x, |d x| ≤ D) (hG : ∀ x, ‖k x‖ ≤ G) (hV : ∀ x, ‖A x‖ ≤ V) :
    ‖spatialCoefficientL2 h‖ ≤ D+2*G+V := by
  apply spatialCoefficientL2_norm_le h
    (add_nonneg (add_nonneg ((abs_nonneg _).trans (hD 0)) (mul_nonneg (by norm_num)
      ((norm_nonneg _).trans (hG 0)))) ((norm_nonneg _).trans (hV 0)))
  exact Eventually.of_forall fun x => (acousticLower_norm_le (d x) (k x) (A x)).trans
    (add_le_add (add_le_add (hD x) (mul_le_mul_of_nonneg_left (hG x) (by norm_num))) (hV x))

theorem acousticLower_coefficient_lipschitzOn {I : Set ℝ}
    {d : ℝ → Space → ℝ} {k : ℝ → Space → Space} {A : ℝ → Space → Space →L[ℝ] Space}
    (h : ∀ t, MemLp (fun x => acousticLower (d t x) (k t x) (A t x)) ∞ (volume : Measure Space))
    {Ld Lk LA : ℝ≥0}
    (hd : ∀ t ∈ I, ∀ s ∈ I, ∀ x, |d t x-d s x| ≤ Ld*dist t s)
    (hk : ∀ t ∈ I, ∀ s ∈ I, ∀ x, ‖k t x-k s x‖ ≤ Lk*dist t s)
    (hA : ∀ t ∈ I, ∀ s ∈ I, ∀ x, ‖A t x-A s x‖ ≤ LA*dist t s) :
    LipschitzOnWith (Ld+2*Lk+LA) (fun t => spatialCoefficientL2 (h t)) I := by
  apply spatialCoefficientL2_lipschitzOn h
  intro t ht s hs
  exact Eventually.of_forall fun x => calc
    _ = ‖acousticLower (d t x-d s x) (k t x-k s x) (A t x-A s x)‖ := by rw [acousticLower_sub]
    _ ≤ Ld*dist t s + 2*(Lk*dist t s) + LA*dist t s :=
      (acousticLower_norm_le _ _ _).trans
        (add_le_add (add_le_add (hd t ht s hs x)
          (mul_le_mul_of_nonneg_left (hk t ht s hs x) (by norm_num))) (hA t ht s hs x))
    _ = _ := by push_cast; ring

end ChaplyginBlowup.Acoustic
