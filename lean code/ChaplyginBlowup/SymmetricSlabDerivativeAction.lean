import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.TimeStrongMultiplication

/-! Actual directional coefficient derivatives act on the time-space weak solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup

open Acoustic TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

private def spatialCommutatorMap (e : Space) (h : ℝ) (M : L² →L[ℝ] L²) : L² →L[ℝ] L² :=
  let U := (translateSpatialL2 (E := K) (h • e)).toLinearIsometry.toContinuousLinearMap
  h⁻¹ • (U.comp M - M.comp U)

private theorem spatialCommutatorMap_apply (e : Space) (h : ℝ) (M : L² →L[ℝ] L²) (u : L²) :
    spatialCommutatorMap e h M u = spatialDifferenceCommutator e h M u := by
  simp only [spatialCommutatorMap,spatialDifferenceCommutator,spatialDifference,smul_apply,
    sub_apply,comp_apply,map_smul,map_sub,LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← smul_sub]
  congr 1
  abel

set_option maxHeartbeats 2500000 in
theorem SymmetricSlabCoefficients.exists_timeL2_differentiatedPrincipal {T : ℝ}
    (S : SymmetricSlabCoefficients T K) (i : Fin 3) (u : TimeL2 T L²) :
    ∃ v : TimeL2 T L², ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc 0 T,
      v t = S.differentiatedPrincipal t ht i (u t) := by
  let A (n : ℕ) (t : ℝ) :=
    spatialCommutatorMap (axis i) (differenceStep n) (S.principalOperator t i)
  let B (t : ℝ) : L² →L[ℝ] L² := if ht : t ∈ Icc 0 T then S.differentiatedPrincipal t ht i else 0
  have hA (n : ℕ) : MemLp (A n) ∞ (timeMeasure T) := by
    let U := (translateSpatialL2 (E := K) (differenceStep n • axis i)).toLinearIsometry.toContinuousLinearMap
    have hCont : ContinuousOn (fun t => S.principalOperator t i) (Icc 0 T) := S.principalContinuous i
    have hPath : ContinuousOn (A n) (Icc 0 T) := by
      change ContinuousOn (fun t => (differenceStep n)⁻¹ •
        (U.comp (S.principalOperator t i) - (S.principalOperator t i).comp U)) (Icc 0 T)
      have hLeft := (continuousOn_const (c := U)).clm_comp hCont
      have hRight := hCont.clm_comp (continuousOn_const (c := U))
      exact ((hLeft.sub hRight).const_smul ((differenceStep n)⁻¹)).congr
        (fun _ _ => by simp only [Pi.smul_apply,Pi.sub_apply])
    exact memLp_top_of_timeContinuousOn (T := T) (E := L² →L[ℝ] L²) hPath
  have htS : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h
  have hN (n : ℕ) : ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ S.derivativeBound i * ‖axis i‖ := by
    filter_upwards [htS] with t ht
    apply opNorm_le_bound _ (mul_nonneg (S.derivativeBoundNonneg i) (norm_nonneg _))
    intro z
    rw [show A n t z = spatialCommutatorMap (axis i) (differenceStep n) (S.principalOperator t i) z from rfl,
      spatialCommutatorMap_apply]
    exact spatialDifferenceCommutator_norm_le (S.principalMemLp t i) (S.principalSpatial t ht i)
      (S.derivativeBoundNonneg i) (S.principalDerivativeNorm t ht i) (axis i) (differenceStep n) z
  have hL : ∀ᵐ t ∂timeMeasure T, ∀ z : L²,
      Tendsto (fun n => A n t z) atTop (𝓝 (B t z)) := by
    filter_upwards [htS] with t ht
    intro z
    simpa only [A,B,dif_pos ht,spatialCommutatorMap_apply,SymmetricSlabCoefficients.principalOperator,
      SymmetricSlabCoefficients.differentiatedPrincipal] using
      spatialDifferenceCommutator_tendsto (S.principalMemLp t i) (S.principalSpatial t ht i)
        (S.derivativeBoundNonneg i) (S.principalDerivativeNorm t ht i) (axis i) z
  obtain ⟨v,hv,_⟩ := exists_timeL2_limit_of_bounded_operator_action A hA hN B hL u
  refine ⟨v,hv.mono fun t h ht => ?_⟩
  simpa only [B,dif_pos ht] using h

end ChaplyginBlowup
