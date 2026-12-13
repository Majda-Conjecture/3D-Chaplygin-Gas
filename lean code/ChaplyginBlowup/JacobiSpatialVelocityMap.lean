import ChaplyginBlowup.SpatialNormalisedEquivalence
import ChaplyginBlowup.JacobiEulerianVelocityTrace
import ChaplyginBlowup.L2OperatorFieldLimits

/-! Recover the actual unweighted physical velocity from the spatial
mass-normalized label field, with the density lower bound as the cost. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 8300000 in
theorem exists_eulerianSpatialVelocityMap {X : Space ≃ₜ Space} {ρ w : Space → ℝ}
    (hp : MeasurePreserving X (massMeasure w) (massMeasure ρ))
    (hρ : Continuous ρ) (hw : AEMeasurable w (volume : Measure Space))
    (hw₀ : ∀ᵐ x ∂(volume : Measure Space), 0 < w x)
    {m : ℝ} (hm : 0 < m) (hMin : ∀ x, m ≤ ρ x) :
    Measure.QuasiMeasurePreserving (X.symm : Space → Space) volume volume ∧
      ∃ P : SpatialL2 →L[ℝ] SpatialL2, ‖P‖ ≤ (Real.sqrt m)⁻¹ ∧
        ∀ q : SpatialL2, ∀ᵐ x ∂(volume : Measure Space),
          P q x = (Real.sqrt (w (X.symm x)))⁻¹ • q (X.symm x) := by
  let ν : Measure Space := volume
  have hρ₀ (x : Space) : 0 < ρ x := hm.trans_le (hMin x)
  have hρAC : ν ≪ massMeasure ρ :=
    withDensity_absolutelyContinuous' (ENNReal.measurable_ofReal.comp_aemeasurable hρ.aemeasurable)
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hρ₀ x)).ne')
  have hX := MeasurePreserving.symm X.toMeasurableEquiv hp
  have hY : Measure.QuasiMeasurePreserving (X.symm : Space → Space) ν ν :=
    (hX.quasiMeasurePreserving.mono_left hρAC).mono_right
      (withDensity_absolutelyContinuous ν (ENNReal.ofReal ∘ w))
  obtain ⟨L,hL⟩ := exists_normalisedSpatialEquiv hp hw hw₀
  obtain ⟨S,hS⟩ := exists_sqrtDensityL2Equiv (E := Space) (μ := ν) hρ.aemeasurable
    (Eventually.of_forall hρ₀)
  let A (x : Space) := (Real.sqrt (ρ x))⁻¹ • (ContinuousLinearMap.id ℝ Space)
  let C := (Real.sqrt m)⁻¹
  have hA : Continuous A :=
    ((Real.continuous_sqrt.comp hρ).inv₀ (fun x => (Real.sqrt_pos.2 (hρ₀ x)).ne')).smul
      continuous_const
  have hN (x : Space) : ‖A x‖ ≤ C := by
    change ‖(Real.sqrt (ρ x))⁻¹ • (ContinuousLinearMap.id ℝ Space)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),ContinuousLinearMap.norm_id,
      mul_one]
    exact inv_anti₀ (Real.sqrt_pos.2 hm) (Real.sqrt_le_sqrt (hMin x))
  have hM : MemLp A ⊤ ν := memLp_top_of_bound hA.aestronglyMeasurable C (Eventually.of_forall hN)
  let P : SpatialL2 →L[ℝ] SpatialL2 := (boundedL2Multiplier hM).comp
    (S.toLinearIsometry.toContinuousLinearMap.comp L.symm.toLinearIsometry.toContinuousLinearMap)
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hP : ‖P‖ ≤ C := by
    apply opNorm_le_bound _ hC
    intro q
    change ‖boundedL2Multiplier hM (S (L.symm q))‖ ≤ _
    have h := (boundedL2Multiplier hM).le_of_opNorm_le
      (boundedL2Multiplier_norm_le hM hC (Eventually.of_forall hN)) (S (L.symm q))
    have hInput : ‖S (L.symm q)‖ = ‖q‖ :=
      (S.norm_map (L.symm q)).trans (L.symm.norm_map q)
    exact h.trans_eq (congrArg (fun r : ℝ => C*r) hInput)
  refine ⟨hY,P,hP,fun q => ?_⟩
  let u := L.symm q
  filter_upwards [boundedL2Multiplier_ae hM (S u),hS u,hY.ae (hL u),hY.ae hw₀]
    with x hPx hSx hQx hx
  change P q x = A x (S u x) at hPx
  change L u (X.symm x) = Real.sqrt (w (X.symm x)) • u (X (X.symm x)) at hQx
  rw [show L u = q from L.apply_symm_apply q,X.apply_symm_apply] at hQx
  rw [hPx,hSx,hQx]
  change (Real.sqrt (ρ x))⁻¹ • (Real.sqrt (ρ x) • u x) =
    (Real.sqrt (w (X.symm x)))⁻¹ • (Real.sqrt (w (X.symm x)) • u x)
  rw [smul_smul,smul_smul,inv_mul_cancel₀ (Real.sqrt_pos.2 (hρ₀ x)).ne',
    inv_mul_cancel₀ (Real.sqrt_pos.2 hx).ne']

end ChaplyginBlowup.Acoustic
