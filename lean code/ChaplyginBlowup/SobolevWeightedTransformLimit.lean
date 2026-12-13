import ChaplyginBlowup.SobolevFrequencyBands
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Lower semicontinuity of the real Sobolev norm under physical L²
convergence, with the exact Plancherel normalization. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal FourierTransform Topology

namespace ChaplyginBlowup.Sobolev

theorem exists_weightedTransform_of_bounded_approximants {s B : ℝ} (hB : 0 ≤ B)
    {U G : ℕ → SpatialL2} {u : SpatialL2} (hU : Tendsto U atTop (𝓝 u))
    (hG : ∀ n, IsWeightedTransform s (U n) (G n))
    (hBound : ∀ᶠ n in atTop, ‖G n‖ ≤ B) :
    ∃ g : SpatialL2, IsWeightedTransform s u g ∧ ‖g‖ ≤ B := by
  let F (n : ℕ) : SpatialL2 := 𝓕 (U n)
  let f : SpatialL2 := 𝓕 u
  let A (n : ℕ) (ξ : Space) := weight s ξ • F n ξ
  let a (ξ : Space) := weight s ξ • f ξ
  have hF : Tendsto F atTop (𝓝 f) :=
    ((Lp.fourierTransformₗᵢ Space ℂ).continuous.tendsto u).comp hU
  obtain ⟨sub,mono,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have hLimit : ∀ᵐ ξ : Space, Tendsto (fun n => A (sub n) ξ) atTop (𝓝 (a ξ)) := by
    filter_upwards [hAE] with ξ hξ
    exact hξ.const_smul (weight s ξ)
  have meas (n : ℕ) : AEStronglyMeasurable (A n) (volume : Measure Space) :=
    (continuous_weight s).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hNorm : ∀ᶠ n in atTop, eLpNorm (A n) 2 (volume : Measure Space) ≤ ENNReal.ofReal B := by
    filter_upwards [hBound] with n h
    rw [← eLpNorm_congr_ae (hG n),← Lp.enorm_def,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h
  have hCap := Lp.eLpNorm_le_of_ae_tendsto
    (mono.tendsto_atTop.eventually hNorm) (fun n => meas (sub n)) hLimit
  have hLp : MemLp a 2 (volume : Measure Space) :=
    ⟨(continuous_weight s).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _),
      hCap.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hLp.toLp a,hLp.coeFn_toLp,?_⟩
  rw [Lp.norm_def,eLpNorm_congr_ae hLp.coeFn_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hCap).trans_eq (ENNReal.toReal_ofReal hB)

end ChaplyginBlowup.Sobolev
