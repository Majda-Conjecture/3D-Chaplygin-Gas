import ChaplyginBlowup.AcousticCanonicalCutoffSources
import ChaplyginBlowup.AcousticDyadicCutoffSourceLimit
import ChaplyginBlowup.AcousticKineticNorm
import ChaplyginBlowup.AcousticMassSourceAlgebra

/-! Unit leading coefficients in the original two source budgets, with
the actual pressure and potential cutoff errors kept separately. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev ChaplyginBlowup.Dyadic

set_option maxHeartbeats 1500000 in
/-- The original ordinary source plus its physical cutoff difference
and its actual forcing correction bound the localized ordinary budget. -/
theorem ordinaryNorm_actual_cut_source_le {T R : ℝ}
    {U F : Variables ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let τ := timeMeasure T
    let χ := outerCutoff R
    let O : Variables ℝ := ⟨cutPressureSourceOfWeakGradient χ c U F.p v,
      fun z => (F.spatialCut R).q z+weakPotentialCutGradient χ U v z,
      cutPotentialSource χ U.potential F.potential v⟩
    let E (z : SpaceTime) := |O.p z-(F.spatialCut R).p z|+‖weakPotentialCutGradient χ U v z‖
    F.Sobolev τ → O.Sobolev τ → (F.spatialCut R).Sobolev τ →
    ordinaryNorm τ O.kinetic ≤ ordinaryNorm τ F.kinetic + ordinaryNorm τ (F.cutError R) + ordinaryNorm τ E := by
  intro τ χ O E hF hO hCut
  let C := F.spatialCut R
  have h₁ (z : SpaceTime) : ‖(O-C).kinetic z‖ ≤ E z := by
    rw [Real.norm_of_nonneg (show 0 ≤ (O-C).kinetic z from Real.sqrt_nonneg _)]
    have he : C.q z+weakPotentialCutGradient χ U v z-C.q z =
        weakPotentialCutGradient χ U v z := by abel
    have h := (O-C).kinetic_le_components z
    change _ ≤ |O.p z-C.p z|+‖C.q z+weakPotentialCutGradient χ U v z-C.q z‖ at h
    exact h.trans_eq (congrArg (fun q => |O.p z-C.p z|+‖q‖) he)
  have h₂ (z : SpaceTime) : ‖(C-F).kinetic z‖ ≤ F.cutError R z := by
    rw [Real.norm_of_nonneg (show 0 ≤ (C-F).kinetic z from Real.sqrt_nonneg _)]
    exact (C-F).kinetic_le_components z
  have hNm₁ : ordinaryNorm τ C.kinetic ≤ ordinaryNorm τ F.kinetic + ordinaryNorm τ (F.cutError R) := by
    calc
      ordinaryNorm τ C.kinetic = ordinaryNorm τ ((C-F)+F).kinetic :=
        congrArg (fun X : Variables ℝ => ordinaryNorm τ X.kinetic) (Variables.sub_add_cancel C F).symm
      _ ≤ ordinaryNorm τ (C-F).kinetic + ordinaryNorm τ F.kinetic :=
        (C-F).ordinary_kinetic_add_le F (hCut.sub hF).kinetic_meas hF.kinetic_meas
      _ = ordinaryNorm τ F.kinetic + ordinaryNorm τ (C-F).kinetic := add_comm _ _
      _ ≤ _ := by
        apply add_le_add_right
        apply lintegral_mono
        intro t
        exact eLpNorm_mono_real (fun x => h₂ (t,x))
  calc
    ordinaryNorm τ O.kinetic = ordinaryNorm τ ((O-C)+C).kinetic :=
      congrArg (fun X : Variables ℝ => ordinaryNorm τ X.kinetic) (Variables.sub_add_cancel O C).symm
    _ ≤ ordinaryNorm τ (O-C).kinetic + ordinaryNorm τ C.kinetic :=
      (O-C).ordinary_kinetic_add_le C (hO.sub hCut).kinetic_meas hCut.kinetic_meas
    _ = ordinaryNorm τ C.kinetic + ordinaryNorm τ (O-C).kinetic := add_comm _ _
    _ ≤ _ := by
      refine add_le_add hNm₁ ?_
      apply lintegral_mono
      intro t
      exact eLpNorm_mono_real (fun x => h₁ (t,x))

set_option maxHeartbeats 1500000 in
/-- The localized annular source keeps coefficient one on the original
annular norm, with only the actual source tail added. -/
theorem Variables.Sobolev.weighted_spatialCut_le {τ : Measure ℝ} [SFinite τ] {W : Variables ℝ}
    (hW : W.Sobolev τ) {R : ℝ} (hR : 0 < R) :
    sourceNorm τ (W.spatialCut R).kinetic ≤ sourceNorm τ W.kinetic + sourceNorm τ (W.cutError R) := by
  let C := W.spatialCut R
  have hC := hW.spatialCut_preserves hR
  have hb (z : SpaceTime) : ‖(C-W).kinetic z‖ ≤ W.cutError R z := by
    rw [Real.norm_of_nonneg (show 0 ≤ (C-W).kinetic z from Real.sqrt_nonneg _)]
    exact (C-W).kinetic_le_components z
  calc
    sourceNorm τ C.kinetic = sourceNorm τ ((C-W)+W).kinetic :=
      congrArg (fun X : Variables ℝ => sourceNorm τ X.kinetic) (Variables.sub_add_cancel C W).symm
    _ ≤ sourceNorm τ (C-W).kinetic + sourceNorm τ W.kinetic :=
      (C-W).weighted_kinetic_add_le W (hC.sub hW).kinetic_meas hW.kinetic_meas
    _ = sourceNorm τ W.kinetic + sourceNorm τ (C-W).kinetic := add_comm _ _
    _ ≤ _ := by
      apply add_le_add_right
      apply ENNReal.tsum_le_tsum
      intro j
      apply mul_le_mul_right
      exact eLpNorm_mono_real hb

end ChaplyginBlowup.Acoustic
