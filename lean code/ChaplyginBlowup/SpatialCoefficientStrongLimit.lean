import ChaplyginBlowup.SpatialDifferenceWeakConvergence
import ChaplyginBlowup.L2OperatorField
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded pointwise convergence gives strong convergence after applying the coefficient. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Multiplication on the spatial Hilbert space with the prescribed bounded coefficient. -/
def spatialCoefficientL2 {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) :
    HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K :=
  operatorFieldOnL2 (volume : Measure Space) (hA.toLp A)

theorem spatialCoefficientL2_ae {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) (u : HilbertSpatialL2 K) :
    ∀ᵐ x ∂(volume : Measure Space), spatialCoefficientL2 hA u x = A x (u x) := by
  filter_upwards [operatorFieldOnL2_ae volume (hA.toLp A) u,hA.coeFn_toLp] with x hx ha
  exact hx.trans (congrArg (fun B : K →L[ℝ] K => B (u x)) ha)

theorem spatialCoefficientL2_norm_le {A : Space → K →L[ℝ] K}
    (hA : MemLp A ∞ (volume : Measure Space)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂(volume : Measure Space), ‖A x‖ ≤ C) :
    ‖spatialCoefficientL2 hA‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [spatialCoefficientL2_ae hA u,hb] with x hx h
  rw [hx]
  exact ((A x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

set_option maxHeartbeats 4200000 in
/-- Pointwise limits of uniformly bounded coefficients act strongly on each
fixed spatial square-integrable vector. -/
theorem tendsto_spatialCoefficientL2_of_ae {A : ℕ → Space → K →L[ℝ] K} {B : Space → K →L[ℝ] K}
    (hA : ∀ n, MemLp (A n) ∞ (volume : Measure Space))
    (hB : MemLp B ∞ (volume : Measure Space)) {C : ℝ} (hC : 0 ≤ C)
    (hAb : ∀ n, ∀ᵐ x ∂(volume : Measure Space), ‖A n x‖ ≤ C)
    (hBb : ∀ᵐ x ∂(volume : Measure Space), ‖B x‖ ≤ C)
    (hLim : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => A n x) atTop (𝓝 (B x)))
    (u : HilbertSpatialL2 K) :
    Tendsto (fun n => spatialCoefficientL2 (hA n) u) atTop (𝓝 (spatialCoefficientL2 hB u)) := by
  let μ : Measure Space := volume
  let D (n : ℕ) := spatialCoefficientL2 (hA n) u - spatialCoefficientL2 hB u
  let F (n : ℕ) (x : Space) := ‖D n x‖ ^ 2
  let M (x : Space) := (2 * C) ^ 2 * ‖u x‖ ^ 2
  have hD (n : ℕ) : ∀ᵐ x ∂μ, D n x = (A n x - B x) (u x) := by
    filter_upwards [spatialCoefficientL2_ae (hA n) u, spatialCoefficientL2_ae hB u,
      Lp.coeFn_sub (spatialCoefficientL2 (hA n) u) (spatialCoefficientL2 hB u)]
      with x ha hb hd
    change D n x = _ at hd
    rw [hd, Pi.sub_apply, ha,hb,sub_apply]
  have hBound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ M x := by
    filter_upwards [hD n,hAb n,hBb] with x hd ha hb
    have hnorm : ‖D n x‖ ≤ (2 * C) * ‖u x‖ := by
      rw [hd]
      have h := (norm_sub_le (A n x) (B x)).trans (add_le_add ha hb)
      rw [← two_mul] at h
      exact ((A n x - B x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    rw [show F n x = ‖D n x‖ ^ 2 from rfl, Real.norm_of_nonneg (sq_nonneg _)]
    change ‖D n x‖ ^ 2 ≤ (2 * C) ^ 2 * ‖u x‖ ^ 2
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hMi : Integrable M μ :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).1).mp (Lp.memLp u)).const_mul _
  have hF : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    (continuous_pow 2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (D n)).norm
  have hFt : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 ((0 : Space → ℝ) x)) := by
    filter_upwards [hLim, ae_all_iff.2 hD] with x hx hDx
    have hBn : Tendsto (fun n => A n x - B x) atTop (𝓝 (0 : K →L[ℝ] K)) := by
      simpa only [sub_self] using hx.sub_const (B x)
    have hv : Tendsto (fun n => (A n x - B x) (u x)) atTop (𝓝 (0 : K)) := by
      simpa only [Function.comp_def,ContinuousLinearMap.apply_apply,map_zero] using
        ((ContinuousLinearMap.apply ℝ K (u x)).continuous.tendsto 0).comp hBn
    have hv' : Tendsto (fun n => D n x) atTop (𝓝 (0 : K)) :=
      hv.congr' (Eventually.of_forall fun n => (hDx n).symm)
    simpa only [Pi.zero_apply,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using hv'.norm.pow 2
  have hI := tendsto_integral_of_dominated_convergence M hF hMi hBound hFt
  simp only [Pi.zero_apply,integral_zero] at hI
  have hNorm (n : ℕ) : ‖D n‖ = Real.sqrt (∫ x, F n x ∂μ) := by
    have hs : ‖D n‖ ^ 2 = ∫ x, F n x ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [real_inner_self_eq_norm_sq,F] <;> rfl
    rw [← hs,Real.sqrt_sq (norm_nonneg _)]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n => ‖D n‖) atTop (𝓝 0)
  simpa only [Function.comp_def,← hNorm,Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hI

end ChaplyginBlowup
