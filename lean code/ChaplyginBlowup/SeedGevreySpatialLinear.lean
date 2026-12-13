import ChaplyginBlowup.SeedGevreySpatialProducts

/-! Apply fixed continuous linear maps to the true Cartesian
derivatives in the profile Gevrey estimates. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem SpatialGevreyL2.postcomp {f : Space → E} (hf : ContDiff ℝ ∞ f)
    (P : E →L[ℝ] F) {A R : ℝ} (hF : SpatialGevreyL2 f A R) :
    SpatialGevreyL2 (P ∘ f) (‖P‖*A) R := by
  intro l D
  let W := orderedDerivative (l.map axis) f
  have he : D = P ∘ W := funext fun x =>
    orderedDerivative_map isOpen_univ _ P hf.contDiffOn (mem_univ x)
  rw [he]
  have hW : MemLp W 2 (volume : Measure Space) := (hF l).1
  have hPoint (x : Space) : ‖(P ∘ W) x‖ ≤ ‖P‖*‖W x‖ := P.le_opNorm _
  have hMem : MemLp (P ∘ W) 2 (volume : Measure Space) :=
    hW.of_le_mul (P.continuous.comp_aestronglyMeasurable hW.1) (Eventually.of_forall hPoint)
  have h := lpNorm_mono_real (hW.norm.const_mul ‖P‖) hPoint
  change lpNorm (P ∘ W) 2 volume ≤ lpNorm (‖P‖ • fun x => ‖W x‖) 2 volume at h
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg P),lpNorm_norm hW.1] at h
  exact ⟨hMem,h.trans ((mul_le_mul_of_nonneg_left (hF l).2 (norm_nonneg P)).trans_eq (by ring))⟩

theorem SpatialGevreySup.postcomp {f : Space → E} (hf : ContDiff ℝ ∞ f)
    (P : E →L[ℝ] F) {A R : ℝ} (hF : SpatialGevreySup f A R) :
    SpatialGevreySup (P ∘ f) (‖P‖*A) R := by
  intro l x
  rw [orderedDerivative_map isOpen_univ _ P hf.contDiffOn (mem_univ x)]
  exact ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hF l x) (norm_nonneg P))).trans_eq (by ring)

theorem SpatialGevreyL2.neg {f : Space → E} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (hF : SpatialGevreyL2 f A R) :
    SpatialGevreyL2 (fun x => -f x) A R := by
  intro l D
  have he : D = -orderedDerivative (l.map axis) f := by
    funext x
    exact orderedDerivative_map isOpen_univ _ (-ContinuousLinearMap.id ℝ E) hf.contDiffOn (mem_univ x)
  rw [he]
  exact ⟨(hF l).1.neg,by simpa only [lpNorm_neg] using (hF l).2⟩

end ChaplyginBlowup.Seed
