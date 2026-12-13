import ChaplyginBlowup.SpatialMollifierAdjoint

/-! Contraction and strong convergence for smoothing followed by an
orthogonal spatial constraint. -/

noncomputable section

open Filter ContinuousLinearMap
open scoped Topology

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem spatialMollifier_norm_apply_le (n : ℕ) (u : L²) :
    ‖spatialMollifier n u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using
    (spatialMollifier (K := K) n).le_of_opNorm_le (spatialMollifier_norm_le (K := K) n) u

theorem projectedSpatialMollifier_norm_apply_le (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (u : L²) :
    ‖spatialMollifier n (W.starProjection u)‖ ≤ ‖u‖ :=
  (spatialMollifier_norm_apply_le n (W.starProjection u)).trans (W.norm_starProjection_apply_le u)

theorem projectedSpatialMollifier_mem (n : ℕ) (W : Submodule ℝ L²) [CompleteSpace W]
    (hW : ∀ d u, W.starProjection (translateSpatialL2 d u) = translateSpatialL2 d (W.starProjection u))
    (u : L²) : spatialMollifier n (W.starProjection u) ∈ W := by
  apply W.starProjection_eq_self_iff.1
  have h := spatialTranslationAverage_commute (spatialSmoothingKernel n)
    (spatialSmoothingKernel_smooth n).continuous (spatialSmoothingKernel_compact n) W.starProjection hW
    (W.starProjection u)
  change W.starProjection (spatialMollifier n (W.starProjection u)) =
    spatialMollifier n (W.starProjection (W.starProjection u)) at h
  rwa [W.starProjection_eq_self_iff.2 (W.starProjection_apply_mem u)] at h

set_option maxHeartbeats 1000000 in
theorem tendsto_projectedSpatialMollifier_of_tendsto (W : Submodule ℝ L²) [CompleteSpace W]
    {v : ℕ → L²} {v₀ : L²} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun n => spatialMollifier n (W.starProjection (v n))) atTop
      (𝓝 (W.starProjection v₀)) := by
  let J (n : ℕ) : L² →L[ℝ] L² := (spatialMollifier n).comp W.starProjection
  have hSmall : Tendsto (fun n => J n (v n - v₀)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => ‖v n - v₀‖)
    · exact Eventually.of_forall fun n => projectedSpatialMollifier_norm_apply_le n W (v n - v₀)
    · simpa only [sub_self,norm_zero] using (hv.sub_const v₀).norm
  have hFixed : Tendsto (fun n => J n v₀) atTop (𝓝 (W.starProjection v₀)) :=
    spatialMollifier_tendsto (W.starProjection v₀)
  have h := hSmall.add hFixed
  simpa only [map_sub,sub_add_cancel,zero_add,J,comp_apply] using h

end ChaplyginBlowup
