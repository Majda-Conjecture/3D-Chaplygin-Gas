import ChaplyginBlowup.SpatialWeakDerivative
import ChaplyginBlowup.TimeSobolevTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A physical derivative proved in the uniform norm can be identified
with a genuine L² time derivative. The compact spatial tests are the
same dense tests used for the weak spatial derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace BoundedContinuousFunction Interval

namespace ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "Cᵇ" => (Space →ᵇ E)
local notation "L²" => HilbertSpatialL2 E

private theorem spatialTest_uniformPair_integrable (φ : SpatialTest E) (U : Cᵇ) :
    Integrable (fun x : Space => ⟪U x,φ x⟫_ℝ) volume := by
  apply (U.continuous.inner φ.contDiff.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport
  intro x hx
  apply subset_tsupport
  exact fun h => hx (by simp [h])

private def spatialTest_uniformPairLinear (φ : SpatialTest E) : Cᵇ →ₗ[ℝ] ℝ where
  toFun U := ∫ x : Space, ⟪U x,φ x⟫_ℝ
  map_add' U V := by
    simp only [BoundedContinuousFunction.add_apply,inner_add_left]
    exact integral_add (spatialTest_uniformPair_integrable φ U) (spatialTest_uniformPair_integrable φ V)
  map_smul' a U := by
    simp only [BoundedContinuousFunction.smul_apply,real_inner_smul_left,RingHom.id_apply,smul_eq_mul]
    rw [integral_const_mul]

private def spatialTest_uniformPair (φ : SpatialTest E) : Cᵇ →L[ℝ] ℝ :=
  (spatialTest_uniformPairLinear φ).mkContinuous (∫ x : Space, ‖φ x‖) (by
    intro U
    change ‖∫ x : Space, ⟪U x,φ x⟫_ℝ‖ ≤ (∫ x : Space, ‖φ x‖)*‖U‖
    apply (norm_integral_le_integral_norm _).trans
    have hφ : Integrable (φ : Space → E) volume :=
      φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    rw [mul_comm,← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hφ.norm.const_mul _) (Eventually.of_forall fun x => (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (BoundedContinuousFunction.norm_coe_le_norm U x) (norm_nonneg _))))

private theorem spatialTest_uniformPair_eq (φ : SpatialTest E) (U : Cᵇ) (u : L²)
    (h : (u : Space → E) =ᵐ[volume] U) :
    spatialTest_uniformPair φ U = ⟪u,spatialTestL2 φ⟫_ℝ := by
  change (∫ x, ⟪U x,φ x⟫_ℝ) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h,spatialTestL2_ae φ] with x hx hφ
  rw [hx,hφ]

set_option maxHeartbeats 11000000 in
theorem hasDerivWithinAt_L2_of_uniform_representatives {T : ℝ} (hT : 0 ≤ T)
    (U : Trace T Cᵇ) (D : Icc 0 T → Cᵇ) (u d : Trace T L²)
    (hU : ∀ t : Icc 0 T, (u t : Space → E) =ᵐ[volume] U t)
    (hD : ∀ t : Icc 0 T, (d t : Space → E) =ᵐ[volume] D t)
    (hTime : ∀ t : Icc 0 T, HasDerivWithinAt (traceExtension hT U) (D t) (Icc 0 T) t) :
    ∀ t : Icc 0 T, HasDerivWithinAt (traceExtension hT u) (d t) (Icc 0 T) t := by
  intro t
  let t₀ := leftEndpoint hT
  let q := traceExtension hT d
  let F (s : ℝ) := u t₀+∫ v in 0..s, q v
  have hq : Continuous q := d.continuous.comp continuous_projIcc
  have hF (s : Icc 0 T) : F s = u s := by
    apply ext_inner_right ℝ
    intro v
    refine (denseRange_spatialTestL2 (K := E)).induction_on v
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro φ
    let L := spatialTest_uniformPair φ
    let P := (innerSL ℝ (E := L²)).flip (spatialTestL2 φ)
    let Z (s : ℝ) := L (traceExtension hT U s)
    have hZ : Continuous Z := L.continuous.comp (U.continuous.comp continuous_projIcc)
    have hDerivative (r : ℝ) (hr : r ∈ Ioo (0:ℝ) s) :
        HasDerivAt Z (P (q r)) r := by
      have hrT : r < T := hr.2.trans_le s.2.2
      let a : Icc 0 T := ⟨r,hr.1.le,hrT.le⟩
      have h₀ := (hTime a).hasDerivAt (Icc_mem_nhds hr.1 hrT)
      have h₁ := L.hasFDerivAt.comp_hasDerivAt r h₀
      have he : L (D a) = P (q r) := by
        change L (D a) = P (d (projIcc 0 T hT r))
        rw [show projIcc 0 T hT r = a from projIcc_of_mem hT a.2]
        exact spatialTest_uniformPair_eq φ (D a) (d a) (hD a)
      exact h₁.congr_deriv he
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.2.1
      hZ.continuousOn hDerivative ((P.continuous.comp hq).intervalIntegrable _ _)
    change P (u t₀+∫ v in 0..s, q v) = P (u s)
    rw [map_add,← P.intervalIntegral_comp_comm (hq.intervalIntegrable _ _),he]
    have hs : Z s = P (u s) := by
      change L (U (projIcc 0 T hT s)) = _
      rw [projIcc_of_mem hT s.2]
      exact spatialTest_uniformPair_eq φ (U s) (u s) (hU s)
    have h₀ : Z 0 = P (u t₀) := by
      change L (U (projIcc 0 T hT 0)) = _
      rw [show projIcc 0 T hT 0 = t₀ from projIcc_of_mem hT t₀.2]
      exact spatialTest_uniformPair_eq φ (U t₀) (u t₀) (hU t₀)
    rw [hs,h₀]
    ring
  have hDt : HasDerivAt F (q t) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 t)
      (hq.stronglyMeasurableAtFilter volume _) hq.continuousAt).const_add (u t₀)
  have hqt : q t = d t := by
    change d (projIcc 0 T hT t) = d t
    rw [projIcc_of_mem hT t.2]
  rw [hqt] at hDt
  apply hDt.hasDerivWithinAt.congr
  · intro s hs
    change u (projIcc 0 T hT s) = F s
    rw [show projIcc 0 T hT s = (⟨s,hs⟩ : Icc 0 T) from projIcc_of_mem hT hs]
    exact (hF ⟨s,hs⟩).symm
  · change u (projIcc 0 T hT t) = F t
    rw [projIcc_of_mem hT t.2]
    exact (hF t).symm

end ChaplyginBlowup.TimeSobolev
