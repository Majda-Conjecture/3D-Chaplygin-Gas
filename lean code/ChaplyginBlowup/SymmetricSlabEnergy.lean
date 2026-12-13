import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.TimeH1EnergyBound

/-! The uniform energy estimate for the original operator on spatial Sobolev fields. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

set_option maxHeartbeats 2400000 in
theorem SymmetricSlabCoefficients.projected_energy_rate {T : ℝ} (S : SymmetricSlabCoefficients T K)
    (W : Submodule ℝ L²) [CompleteSpace W] {t : ℝ} (ht : t ∈ Icc 0 T)
    {u : L²} (hu : u ∈ W) (du : Fin 3 → L²)
    (hdu : ∀ i, IsSpatialWeakDerivative (axis i) u (du i)) (e : L²) :
    2 * ⟪u,W.starProjection ((∑ i, S.principalOperator t i (du i)) + S.lower t u) + e⟫ ≤
      (2 * S.energyGrowth + 1) * ‖u‖^2 + ‖e‖^2 := by
  have hA (i : Fin 3) : ⟪u,S.principalOperator t i (du i)⟫ ≤
      (S.derivativeBound i * ‖axis i‖ / 2) * ‖u‖^2 :=
    spatialCoefficient_principal_inner_le (S.principalMemLp t i) (S.principalSpatial t ht i)
      (S.derivativeBoundNonneg i) (S.principalDerivativeNorm t ht i)
      (Eventually.of_forall (S.principalSymmetric t ht i)) (hdu i)
  have hB : ⟪u,S.lower t u⟫ ≤ S.lowerBound * ‖u‖^2 := calc
    _ ≤ ‖u‖ * ‖S.lower t u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (S.lowerBound * ‖u‖) := mul_le_mul_of_nonneg_left
      ((S.lower t).le_of_opNorm_le (S.lowerNorm t ht) u) (norm_nonneg _)
    _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hA i)
  rw [← Finset.sum_mul] at hsum
  rw [inner_add_right,← W.inner_starProjection_left_eq_right,W.starProjection_eq_self_iff.2 hu,
    inner_add_right,inner_sum]
  unfold energyGrowth
  nlinarith only [hsum,hB,real_inner_le_norm u e,sq_nonneg (‖u‖-‖e‖)]

set_option maxHeartbeats 1800000 in
theorem SymmetricSlabCoefficients.trace_norm_sq_of_projected_energy {T : ℝ}
    (S : SymmetricSlabCoefficients T K) (W : Submodule ℝ L²) [CompleteSpace W]
    (hT : 0 < T) (u : H1 (E := L²) T) (e : TimeL2 T L²) :
    (∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc 0 T, ∃ du : Fin 3 → L²,
      let v := (u : Graph T L²).fst t
      v ∈ W ∧ (∀ i, IsSpatialWeakDerivative (axis i) v (du i)) ∧
        (u : Graph T L²).snd t =
          W.starProjection ((∑ i, S.principalOperator t i (du i)) + S.lower t v) + e t) →
    ∀ t : Icc (0 : ℝ) T, ‖trace hT u t‖^2 ≤ Real.exp ((2*S.energyGrowth+1)*(t : ℝ)) *
      (‖trace hT u (leftEndpoint hT.le)‖^2 + ‖e‖^2) := by
  intro h
  apply trace_norm_sq_le_of_energy_growth hT (by linarith only [S.energyGrowth_nonneg]) u e
  filter_upwards [h,ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := T))]
    with t ht htM
  have htS := Ioc_subset_Icc_self htM
  obtain ⟨du,hu,hdu,hEq⟩ := ht htS
  rw [hEq]
  exact S.projected_energy_rate W htS hu du hdu (e t)

end ChaplyginBlowup
