import ChaplyginBlowup.SpatialDifferenceLimit
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Weak limits of difference quotients retain the true fixed projection constraint. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace ENNReal

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Spatial translation is strongly continuous in the genuine (L²) space. -/
theorem continuous_translateSpatialL2 (u : HilbertSpatialL2 K) :
    Continuous (fun q : Space => translateSpatialL2 q u) := by
  let F (q : Space) : C(Space,Space) := ⟨(q + ·),continuous_const.add continuous_id⟩
  have hF : Continuous F := ContinuousMap.continuous_of_continuous_uncurry F
    (show Continuous (fun p : Space × Space => p.1 + p.2) from continuous_fst.add continuous_snd)
  exact continuous_const.compMeasurePreservingLp hF
    (fun q => measurePreserving_add_left (volume : Measure Space) q) ENNReal.ofNat_ne_top

set_option maxHeartbeats 3400000 in
/-- Bounded difference quotients converge weakly against all spatial (L²)
vectors once the distributional derivative is represented in that space. -/
theorem tendsto_inner_spatialDifference_of_weakDerivative (e : Space) (u w : HilbertSpatialL2 K)
    (hw : IsSpatialWeakDerivative e u w) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ h ∈ Ioc (0 : ℝ) 1, ‖spatialDifference e h u‖ ≤ C) (v : HilbertSpatialL2 K) :
    Tendsto (fun n => ⟪spatialDifference e (differenceStep n) u,v⟫) atTop (𝓝 ⟪w,v⟫) := by
  let x (n : ℕ) := spatialDifference e (differenceStep n) u
  let D := C + ‖w‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨_,⟨φ,rfl⟩,hφ⟩ := Metric.mem_closure_iff.mp (denseRange_spatialTestL2 (K := K) v)
    (ε / (2 * D)) (by positivity)
  let p := spatialTestL2 φ
  rw [dist_eq_norm] at hφ
  have hSmall : D * ‖v - p‖ < ε / 2 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hD)).mp hφ
    change ‖v - p‖ * (2 * D) < ε at h
    nlinarith only [h]
  have hp := spatialDifference_pairing_tendsto e u φ
  rw [← hw φ] at hp
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hp (ε / 2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have hB : ‖x n‖ ≤ C := hBound _ ⟨differenceStep_pos n,differenceStep_le_one n⟩
  have h₁ : dist ⟪x n,v⟫ ⟪x n,p⟫ ≤ C * ‖v-p‖ := by
    rw [Real.dist_eq, ← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have h₂ : dist ⟪w,p⟫ ⟪w,v⟫ ≤ ‖w‖ * ‖v-p‖ := by
    rw [dist_comm, Real.dist_eq, ← inner_sub_right]
    exact abs_real_inner_le_norm _ _
  have h₃ : dist ⟪x n,p⟫ ⟪w,p⟫ < ε / 2 := hN n hn
  have hR : C * ‖v-p‖ + ‖w‖ * ‖v-p‖ ≤ D * ‖v-p‖ := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  exact (dist_triangle4 ⟪x n,v⟫ ⟪x n,p⟫ ⟪w,p⟫ ⟪w,v⟫).trans_lt (by
    linarith only [h₁,h₂,h₃,hR,hSmall])

/-- The weak derivative remains in the fixed closed subspace if the true
finite differences belong to that subspace. -/
theorem spatialWeakDerivative_mem_of_difference_mem (e : Space) (u w : HilbertSpatialL2 K)
    (hw : IsSpatialWeakDerivative e u w) (W : Submodule ℝ (HilbertSpatialL2 K)) [CompleteSpace W]
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ h ∈ Ioc (0 : ℝ) 1, ‖spatialDifference e h u‖ ≤ C)
    (hMem : ∀ h ∈ Ioc (0 : ℝ) 1, spatialDifference e h u ∈ W) : w ∈ W := by
  let q := w - W.starProjection w
  have hq : q ∈ Wᗮ := W.sub_starProjection_mem_orthogonal w
  have hZero (n : ℕ) : ⟪spatialDifference e (differenceStep n) u,q⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (hMem _ ⟨differenceStep_pos n,differenceStep_le_one n⟩) hq
  have hL := tendsto_inner_spatialDifference_of_weakDerivative e u w hw hC hBound q
  simp only [hZero] at hL
  have hz : ⟪w,q⟫ = 0 := tendsto_nhds_unique hL tendsto_const_nhds
  have hOrth : ⟪W.starProjection w,q⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem w) hq
  have hSelf : ⟪q,q⟫ = 0 := by
    change ⟪w - W.starProjection w,q⟫ = 0
    rw [inner_sub_left,hz,hOrth,sub_zero]
  have hEq : w = W.starProjection w := sub_eq_zero.mp (inner_self_eq_zero.mp hSelf)
  exact hEq ▸ W.starProjection_apply_mem w

end ChaplyginBlowup
