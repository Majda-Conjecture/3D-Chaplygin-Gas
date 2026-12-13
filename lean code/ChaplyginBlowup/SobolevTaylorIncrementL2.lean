import ChaplyginBlowup.SobolevTaylorTelescoping
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The zeroth-order estimate in the Sobolev Taylor decomposition.
The increment is the difference of the same two physical compositions. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Sobolev

theorem taylorIncrement_memLp_and_norm_le
    {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : E → F) (hG : ContDiff ℝ 1 G) {D : ℝ} (hD : 0 ≤ D)
    (u v : X → E) (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hdiff : MemLp (fun x => v x-u x) 2 μ)
    (segment : ∀ᵐ x ∂μ, ∀ a ∈ Icc (0:ℝ) 1, ‖fderiv ℝ G (u x+a • (v x-u x))‖ ≤ D) :
    MemLp (fun x => G (v x)-G (u x)) 2 μ ∧
      lpNorm (fun x => G (v x)-G (u x)) 2 μ ≤ D*lpNorm (fun x => v x-u x) 2 μ := by
  have hComp : AEStronglyMeasurable (fun x => G (v x)-G (u x)) μ :=
    (hG.continuous.comp_aestronglyMeasurable hv).sub (hG.continuous.comp_aestronglyMeasurable hu)
  have dominated : ∀ᵐ x ∂μ, ‖G (v x)-G (u x)‖ ≤ D*‖v x-u x‖ := by
    filter_upwards [segment] with x hx
    let δ := v x-u x
    have value := taylorSegmentAverage_apply G hG (u x) δ
    have eq : u x+δ = v x := by dsimp only [δ]; abel
    rw [eq] at value
    rw [← value]
    exact ((taylorSegmentAverage G (u x) δ).le_opNorm δ).trans
      (mul_le_mul_of_nonneg_right (norm_taylorSegmentAverage_le G (u x) δ hx) (norm_nonneg δ))
  have hLp := hdiff.of_le_mul hComp dominated
  refine ⟨hLp,?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul dominated (2:ℝ≥0∞)
  rw [← toReal_eLpNorm hLp.1,← toReal_eLpNorm hdiff.1]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hdiff.eLpNorm_ne_top) h

end ChaplyginBlowup.Sobolev
