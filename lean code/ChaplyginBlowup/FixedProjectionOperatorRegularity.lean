import ChaplyginBlowup.SpatialCoefficientDifferentiation
import ChaplyginBlowup.SpatialDifferenceDerivative
import ChaplyginBlowup.FixedProjectionVariational

/-! Fixed-projection regularity from strong commutator limits on the actual Hilbert space. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Variational

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem starProjection_spatialDifference_eq (W : Submodule ℝ (HilbertSpatialL2 K)) [CompleteSpace W]
    (hComm : ∀ d (u : HilbertSpatialL2 K), W.starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d (W.starProjection u)) (e : Space) (h : ℝ) (u : HilbertSpatialL2 K) :
    W.starProjection (spatialDifference e h u) = spatialDifference e h (W.starProjection u) := by
  simp only [spatialDifference,map_smul,map_sub,hComm]

set_option maxHeartbeats 4100000 in
/-- A genuine uniform bound and strong limit for the commutator give the
differentiated projected equation without requiring operator-norm differentiability
of a pointwise coefficient. -/
theorem exists_fixedProjection_spatialWeakDerivative_of_commutator
    (W : Submodule ℝ (HilbertSpatialL2 K)) [CompleteSpace W]
    (hComm : ∀ d (u : HilbertSpatialL2 K), W.starProjection (translateSpatialL2 d u) =
      translateSpatialL2 d (W.starProjection u))
    (L B : HilbertSpatialL2 K →L[ℝ] HilbertSpatialL2 K)
    {κ : ℝ} (hκ : 0 < κ) (hco : ∀ y ∈ W, κ * ‖y‖ ^ 2 ≤ ⟪L y,y⟫)
    (e : Space) {y g ge : HilbertSpatialL2 K} (hy : y ∈ W)
    (he : W.starProjection (L y) = W.starProjection g)
    (hg : IsSpatialWeakDerivative e g ge)
    {D : ℝ} (hD : 0 ≤ D)
    (hNorm : ∀ h ∈ Ioc (0 : ℝ) 1, ‖spatialDifferenceCommutator e h L y‖ ≤ D)
    (hCommLim : Tendsto (fun n => spatialDifferenceCommutator e (differenceStep n) L y)
      atTop (𝓝 (B y))) :
    ∃ w : HilbertSpatialL2 K, IsSpatialWeakDerivative e y w ∧ w ∈ W ∧
      W.starProjection (L w) = W.starProjection (ge - B y) ∧
      κ * ‖w‖ ≤ ‖W.starProjection (ge - B y)‖ := by
  let P := W.starProjection
  let C := (‖ge‖ + D) / κ
  have hC₀ : 0 ≤ C := by dsimp only [C]; positivity
  have hDif (h : ℝ) : P (L (spatialDifference e h y)) =
      P (spatialDifference e h g - spatialDifferenceCommutator e h L y) := by
    have hh : P (spatialDifference e h (L y)) = P (spatialDifference e h g) := by
      rw [show P = W.starProjection from rfl, starProjection_spatialDifference_eq W hComm,
        starProjection_spatialDifference_eq W hComm, he]
    simp only [spatialDifferenceCommutator,map_sub,hh]
    abel
  have hMem (h : ℝ) : spatialDifference e h y ∈ W := by
    have hp : P (spatialDifference e h y) = spatialDifference e h y := by
      rw [show P = W.starProjection from rfl,starProjection_spatialDifference_eq W hComm,
        W.starProjection_eq_self_iff.mpr hy]
    exact hp ▸ W.starProjection_apply_mem (spatialDifference e h y)
  have hgB (h : ℝ) : ‖spatialDifference e h g‖ ≤ ‖ge‖ :=
    spatialDifference_norm_le_of_weakDerivative e g ge hg h
  have hyB (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) 1) : ‖spatialDifference e h y‖ ≤ C := by
    apply (le_div_iff₀ hκ).mpr
    rw [mul_comm]
    calc
      _ ≤ ‖P (spatialDifference e h g - spatialDifferenceCommutator e h L y)‖ :=
        fixedProjection_solution_bound W L hco (hMem h) (hDif h)
      _ ≤ ‖spatialDifference e h g - spatialDifferenceCommutator e h L y‖ :=
        W.norm_starProjection_apply_le _
      _ ≤ ‖spatialDifference e h g‖ + ‖spatialDifferenceCommutator e h L y‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hgB h) (hNorm h hh)
  obtain ⟨w,hw,_⟩ := exists_spatialWeakDerivative_of_difference_bound e y hC₀ hyB
  have hwW : w ∈ W := spatialWeakDerivative_mem_of_difference_mem e y w hw W hC₀ hyB (fun h _ => hMem h)
  have hWeakY (v : HilbertSpatialL2 K) := tendsto_inner_spatialDifference_of_weakDerivative e y w hw hC₀ hyB v
  have hWeakG (v : HilbertSpatialL2 K) :
      Tendsto (fun n => ⟪spatialDifference e (differenceStep n) g -
        spatialDifferenceCommutator e (differenceStep n) L y,v⟫) atTop (𝓝 ⟪ge - B y,v⟫) := by
    have h₁ := tendsto_inner_spatialDifference_of_weakDerivative e g ge hg
      (norm_nonneg _) (fun h _ => hgB h) v
    have h₂ : Continuous (fun x : HilbertSpatialL2 K => ⟪x,v⟫) := continuous_id.inner continuous_const
    simpa only [inner_sub_left,Function.comp_def] using h₁.sub ((h₂.tendsto (B y)).comp hCommLim)
  have hEq := fixedProjection_eq_of_weak_limits W L hWeakY hWeakG (fun n => hDif (differenceStep n))
  exact ⟨w,hw,hwW,hEq,fixedProjection_solution_bound W L hco hwW hEq⟩

end ChaplyginBlowup.Variational
