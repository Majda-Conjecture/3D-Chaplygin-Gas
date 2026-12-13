import ChaplyginBlowup.Equation
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A finite weighted integral of an actual smooth flow derivative gives
its L² membership and the real-valued norm bound. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

theorem flow_norm_of_eLpNorm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : ContDiff ℝ ∞ f) (m : ℕ) (μ : Measure Space) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm (iteratedFDeriv ℝ m f) 2 μ ≤ ENNReal.ofReal B) :
    MemLp (iteratedFDeriv ℝ m f) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m f) 2 μ ≤ B := by
  have hF := hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hMem : MemLp (iteratedFDeriv ℝ m f) 2 μ :=
    ⟨hF.aestronglyMeasurable, h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hMem, ?_⟩
  rwa [← ofReal_lpNorm hMem, ENNReal.ofReal_le_ofReal_iff hB] at h

end ChaplyginBlowup.Acoustic
