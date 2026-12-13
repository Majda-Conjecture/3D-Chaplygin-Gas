import ChaplyginBlowup.FrozenCoefficientLeibniz

/-! The norm of the differentiated forcing contains the actual source
jet and only lower-order solution jets in the coefficient terms. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup

variable {D V W X : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 8500000 in
theorem norm_iteratedFDerivWithin_frozen_bilinear_forcing_le
    (B : V →L[ℝ] W →L[ℝ] X) (hB : ‖B‖ ≤ 1) {S : Set D} (hS : UniqueDiffOn ℝ S) {x : D}
    (hx : x ∈ S) {a : D → V} {u : D → W} {g : D → X}
    (ha : ContDiffOn ℝ ∞ a S) (hu : ContDiffOn ℝ ∞ u S) (hg : ContDiffOn ℝ ∞ g S)
    (m : ℕ) :
    ‖iteratedFDerivWithin ℝ m (fun y => B (a y-a x) (u y)+g y) S x‖ ≤
      ‖iteratedFDerivWithin ℝ m g S x‖+
        ∑ j ∈ range m, (m.choose (j+1):ℝ)*‖iteratedFDerivWithin ℝ (j+1) a S x‖*
          ‖iteratedFDerivWithin ℝ (m-(j+1)) u S x‖ := by
  let r (y : D) := B (a y-a x) (u y)
  have hδ : ContDiffOn ℝ ∞ (fun y => a y-a x) S := ha.sub contDiffOn_const
  have hr : ContDiffOn ℝ ∞ r S := (B.contDiff.comp_contDiffOn hδ).clm_apply hu
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  change ‖iteratedFDerivWithin ℝ m (r+g) S x‖ ≤ _
  rw [iteratedFDerivWithin_add_apply ((hr x hx).of_le hm) ((hg x hx).of_le hm) hS hx,add_comm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl
    (norm_iteratedFDerivWithin_bilinear_sub_const_le B hB hS hx ha hu m))

end ChaplyginBlowup
