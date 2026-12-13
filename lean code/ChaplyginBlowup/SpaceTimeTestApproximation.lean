import ChaplyginBlowup.SpaceTimeConvolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening

/-! Compactly supported (C^1) tests on an open space-time set can be
used in a first-order weak identity by mollifying the test. The support
of the tests remains in one compact subset of the original open set. -/

noncomputable section

open Set Filter MeasureTheory Metric ContinuousLinearMap
open ChaplyginBlowup.Acoustic
open scoped ContDiff Topology Convolution Pointwise

namespace ChaplyginBlowup

private theorem norm_normedConvolution_le_three {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : ContDiffBump (0 : SpaceTime)) {g : SpaceTime → E}
    (hg : Continuous g) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) (x : SpaceTime) :
    ‖(B.normed (volume : Measure SpaceTime) ⋆[lsmul ℝ ℝ] g) x‖ ≤ 3*C := by
  let w := (B.normed (volume : Measure SpaceTime) ⋆[lsmul ℝ ℝ] g) x
  have hDist (y : SpaceTime) (hy : y ∈ ball x B.rOut) : dist (g y) (g x) ≤ 2*C := by
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hC y) (hC x))
  have hApprox : ‖w-g x‖ ≤ 2*C := by
    simpa only [dist_eq_norm,w] using B.dist_normed_convolution_le hg.aestronglyMeasurable hDist
  calc
    ‖w‖ = ‖(w-g x)+g x‖ := by rw [sub_add_cancel]
    _ ≤ ‖w-g x‖+‖g x‖ := norm_add_le _ _
    _ ≤ 2*C+C := add_le_add hApprox (hC x)
    _ = 3*C := by ring

set_option maxHeartbeats 6200000 in
theorem exists_smoothTest_approximation_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {O : Set SpaceTime} (hO : IsOpen O) {φ : SpaceTime → E}
    (hφ : ContDiff ℝ 1 φ) (hK : HasCompactSupport φ) (hOφ : tsupport φ ⊆ O) :
    ∃ (K : Set SpaceTime) (ψ : ℕ → SpaceTime → E) (C : ℝ),
      IsCompact K ∧ K ⊆ O ∧ tsupport φ ⊆ K ∧ 0 ≤ C ∧
      (∀ n, ContDiff ℝ ∞ (ψ n) ∧ tsupport (ψ n) ⊆ K) ∧
      (∀ n z, ‖ψ n z‖ ≤ C ∧ ‖fderiv ℝ (ψ n) z‖ ≤ C) ∧
      (∀ z, Tendsto (fun n => ψ n z) atTop (𝓝 (φ z))) ∧
      ∀ z, Tendsto (fun n => fderiv ℝ (ψ n) z) atTop (𝓝 (fderiv ℝ φ z)) := by
  obtain ⟨r,hr,hKopen⟩ := hK.isCompact.exists_cthickening_subset_open hO hOφ
  let K := cthickening r (tsupport φ)
  let δ (n : ℕ) : ℝ := r*((1:ℝ)/((n:ℝ)+1))
  have hδpos (n : ℕ) : 0 < δ n := by dsimp only [δ]; positivity
  have hδbound (n : ℕ) : δ n ≤ r := mul_le_of_le_one_right hr.le
    ((div_le_one (by positivity : (0:ℝ) < (n:ℝ)+1)).2 (by simp))
  let B (n : ℕ) : ContDiffBump (0:SpaceTime) :=
    ⟨δ n/2,δ n,half_pos (hδpos n),half_lt_self (hδpos n)⟩
  have hδ : Tendsto (fun n => (B n).rOut) atTop (𝓝 0) := by
    simpa only [B,δ,mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
  let μ := (volume : Measure SpaceTime)
  let L : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  let ψ (n : ℕ) := (B n).normed μ ⋆[L,μ] φ
  let D := fderiv ℝ φ
  have hDc : Continuous D := hφ.continuous_fderiv one_ne_zero
  have hψ (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    (B n).hasCompactSupport_normed.contDiff_convolution_left L
      (B n).contDiff_normed hφ.continuous.locallyIntegrable
  have hD (n : ℕ) (z : SpaceTime) :
      fderiv ℝ (ψ n) z = ((B n).normed μ ⋆[lsmul ℝ ℝ,μ] D) z := by
    rw [(hK.hasFDerivAt_convolution_right L ((B n).integrable_normed.locallyIntegrable)
      hφ z).fderiv]
    simp only [convolution_def]
    apply integral_congr_ae
    filter_upwards with y
    apply ContinuousLinearMap.ext
    intro e
    rfl
  have hS (n : ℕ) : tsupport (ψ n) ⊆ K := by
    apply closure_minimal _ isClosed_cthickening
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := support_convolution_subset L hz
    rw [(B n).support_normed_eq] at ha
    have ha' : ‖a‖ < δ n := by simpa only [mem_ball,dist_zero_right,B] using ha
    exact mem_cthickening_of_dist_le _ b r _ (subset_tsupport _ hb)
      (by rw [dist_eq_norm,add_sub_cancel_right]; exact ha'.le.trans (hδbound n))
  obtain ⟨C₀,hC₀⟩ := hK.exists_bound_of_continuous hφ.continuous
  obtain ⟨C₁,hC₁⟩ := (hK.fderiv ℝ).exists_bound_of_continuous hDc
  let C := 3*max C₀ C₁
  refine ⟨K,ψ,C,hK.isCompact.cthickening,hKopen,self_subset_cthickening _,
    mul_nonneg (by norm_num) ((norm_nonneg _).trans ((hC₀ 0).trans (le_max_left _ _))),
    fun n => ⟨hψ n,hS n⟩, ?_, ?_, ?_⟩
  · intro n z
    refine ⟨?_,?_⟩
    · exact (norm_normedConvolution_le_three (B n) hφ.continuous hC₀ z).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · rw [hD n z]
      exact (norm_normedConvolution_le_three (B n) hDc hC₁ z).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  · intro z
    exact ContDiffBump.convolution_tendsto_right_of_continuous hδ hφ.continuous z
  · intro z
    simp only [hD]
    exact ContDiffBump.convolution_tendsto_right_of_continuous hδ hDc z

end ChaplyginBlowup
