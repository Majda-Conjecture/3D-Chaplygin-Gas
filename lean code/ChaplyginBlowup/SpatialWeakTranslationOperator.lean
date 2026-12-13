import ChaplyginBlowup.SpatialAverageWeakDerivative
import ChaplyginBlowup.SpatialTranslationComposition

/-! Weak differentiation is compatible with bounded maps intertwining the
spatial translation actions, including genuine component maps on L². -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
theorem IsSpatialWeakDerivative.of_hasDerivAt_translate_zero
    {e : Space} {u w : HilbertSpatialL2 E}
    (h : HasDerivAt (fun s : ℝ => translateSpatialL2 (s • e) u) w 0) :
    IsSpatialWeakDerivative e u w := by
  intro φ
  have hStrong : Tendsto (fun s : ℝ => spatialDifference e s u) (𝓝[≠] 0) (𝓝 w) := by
    simpa only [zero_add,zero_smul,translateSpatialL2_zero,spatialDifference] using h.tendsto_slope_zero
  exact tendsto_nhds_unique (((continuous_id.inner continuous_const).tendsto w).comp hStrong)
    (spatialDifference_pairing_tendsto_zero e u φ)

omit [CompleteSpace F] in
theorem IsSpatialWeakDerivative.map_commuting_translation {e : Space} {u du : HilbertSpatialL2 E}
    (hu : IsSpatialWeakDerivative e u du) (P : HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 F)
    (hP : ∀ d v, P (translateSpatialL2 d v) = translateSpatialL2 d (P v)) :
    IsSpatialWeakDerivative e (P u) (P du) := by
  have h := P.hasFDerivAt.comp_hasDerivAt 0 (hu.hasDerivAt_translate 0)
  apply IsSpatialWeakDerivative.of_hasDerivAt_translate_zero
  simpa only [Function.comp_def,hP,zero_smul,translateSpatialL2_zero] using h

omit [CompleteSpace F] in
theorem IsSpatialWeakDerivative.compLpL {e : Space} {u du : HilbertSpatialL2 E}
    (hu : IsSpatialWeakDerivative e u du) (P : E →L[ℝ] F) :
    IsSpatialWeakDerivative e (P.compLpL 2 (volume : Measure Space) u)
      (P.compLpL 2 (volume : Measure Space) du) :=
  hu.map_commuting_translation _ fun d v => (spatialTranslate_compLpL_eq P d v).symm

theorem spatialMollifier_map_commuting_translation (n : ℕ)
    (P : HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 F)
    (hP : ∀ d v, P (translateSpatialL2 d v) = translateSpatialL2 d (P v))
    (u : HilbertSpatialL2 E) :
    P (spatialMollifier n u) = spatialMollifier n (P u) := by
  let k := spatialSmoothingKernel n
  have hC : Continuous (fun d => k d • translateSpatialL2 d u) :=
    (spatialSmoothingKernel_smooth n).continuous.smul (continuous_translateSpatialL2 u)
  have hi : Integrable (fun d => k d • translateSpatialL2 d u) volume :=
    hC.integrable_of_hasCompactSupport (spatialSmoothingKernel_compact n).smul_right
  change P (∫ d, k d • translateSpatialL2 d u) = ∫ d, k d • translateSpatialL2 d (P u)
  rw [← P.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with d
  simp only [map_smul,hP]

theorem spatialMollifierDerivative_map_commuting_translation (n : ℕ) (e : Space)
    (P : HilbertSpatialL2 E →L[ℝ] HilbertSpatialL2 F)
    (hP : ∀ d v, P (translateSpatialL2 d v) = translateSpatialL2 d (P v))
    (u : HilbertSpatialL2 E) :
    P (spatialMollifierDerivative n e u) = spatialMollifierDerivative n e (P u) := by
  have h := (spatialMollifier_hasWeakDerivative n e u).map_commuting_translation P hP
  rw [spatialMollifier_map_commuting_translation n P hP u] at h
  exact h.unique (spatialMollifier_hasWeakDerivative n e (P u))

end ChaplyginBlowup
