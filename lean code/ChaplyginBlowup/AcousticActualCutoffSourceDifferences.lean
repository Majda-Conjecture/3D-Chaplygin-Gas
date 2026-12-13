import ChaplyginBlowup.AcousticCutSourceNormBounds
import ChaplyginBlowup.AcousticWeakCutoffForcingLimit
import ChaplyginBlowup.AcousticDifference

/-! Quantify the actual cutoff error itself so that only the errors,
and not the original source budgets, are summed over a family. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 2800000 in
/-- The ordinary norm of the true cutoff source difference is bounded
by the original source tail and the physical cutoff correction. -/
theorem ordinaryNorm_actual_cut_source_difference_le {T R : ℝ}
    {U F : Variables ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space} :
    let τ := timeMeasure T
    let χ := outerCutoff R
    let O : Variables ℝ := ⟨cutPressureSourceOfWeakGradient χ c U F.p v,
      fun z => (F.spatialCut R).q z+weakPotentialCutGradient χ U v z,
      cutPotentialSource χ U.potential F.potential v⟩
    let e (z : SpaceTime) := |O.p z-(F.spatialCut R).p z|+‖weakPotentialCutGradient χ U v z‖
    F.Sobolev τ → O.Sobolev τ → (F.spatialCut R).Sobolev τ →
    ordinaryNorm τ (O-F).kinetic ≤ ordinaryNorm τ (F.cutError R)+ordinaryNorm τ e := by
  intro τ χ O e hF hO hCut
  let C := F.spatialCut R
  have hEq : (fun z => weakPotentialCutGradient χ U v z) = O.q-C.q := by
    funext z
    change _ = C.q z+weakPotentialCutGradient χ U v z-C.q z
    abel
  have he : AEStronglyMeasurable e (τ.prod volume) := by
    have hQ := (hO.q_meas.sub hCut.q_meas).norm
    rw [← hEq] at hQ
    exact (hO.p_meas.sub hCut.p_meas).norm.add hQ
  have hBound (z : SpaceTime) : ‖(O-F).kinetic z‖ ≤ (F.cutError R+e) z := by
    rw [← (O-F).kineticPair_norm z,Real.norm_of_nonneg (norm_nonneg _)]
    have hz : (O-F).kineticPair z = (C-F).kineticPair z+(O-C).kineticPair z := by
      simp only [Variables.kineticPair_sub,Pi.sub_apply]
      abel
    rw [hz]
    refine (norm_add_le _ _).trans ?_
    rw [(C-F).kineticPair_norm,(O-C).kineticPair_norm]
    have h₁ : (C-F).kinetic z ≤ F.cutError R z := (C-F).kinetic_le_components z
    have h₂ := (O-C).kinetic_le_components z
    change (O-C).kinetic z ≤ |O.p z-C.p z|+‖(O.q-C.q) z‖ at h₂
    rw [← hEq] at h₂
    exact add_le_add h₁ h₂
  refine (show ordinaryNorm τ (O-F).kinetic ≤ ordinaryNorm τ (F.cutError R+e) from
    lintegral_mono fun t => eLpNorm_mono_real fun x => hBound (t,x)).trans ?_
  exact ordinaryNorm_add_le (Variables.cutError_meas hF R) he

/-- The annular difference keeps the actual cutoff tail, including the
potential-gradient correction. -/
theorem sourceNorm_cut_source_difference_le {τ : Measure ℝ} (W : Variables ℝ) (R : ℝ) :
    sourceNorm τ (W.spatialCut R-W).kinetic ≤ sourceNorm τ (W.cutError R) := by
  apply ENNReal.tsum_le_tsum
  intro j
  apply mul_le_mul_right
  apply eLpNorm_mono_real
  intro z
  rw [Real.norm_of_nonneg (show 0 ≤ (W.spatialCut R-W).kinetic z from Real.sqrt_nonneg _)]
  exact (W.spatialCut R-W).kinetic_le_components z

end ChaplyginBlowup.Acoustic
