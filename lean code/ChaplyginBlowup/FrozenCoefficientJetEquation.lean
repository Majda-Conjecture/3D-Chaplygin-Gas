import ChaplyginBlowup.FrozenCoefficientLeibniz

/-! Differentiate the exact inhomogeneous equation with the coefficient of
order zero kept on the same side. The remaining function retains only the
original forcing and positive-order coefficient terms. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup

variable {D V W X : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 9500000 in
theorem iteratedFDerivWithin_bilinear_eq_frozen_add
    (B : V →L[ℝ] W →L[ℝ] X) {S : Set D} (hS : UniqueDiffOn ℝ S) {x : D}
    (hx : x ∈ S) {a : D → V} {u : D → W} {g : D → X}
    (ha : ContDiffOn ℝ ∞ a S) (hu : ContDiffOn ℝ ∞ u S) (hg : ContDiffOn ℝ ∞ g S)
    (m : ℕ) (v : Fin m → D) :
    iteratedFDerivWithin ℝ m (fun y => B (a y) (u y)+g y) S x v =
      B (a x) (iteratedFDerivWithin ℝ m u S x v)+
        iteratedFDerivWithin ℝ m (fun y => B (a y-a x) (u y)+g y) S x v := by
  let L := B (a x)
  let r (y : D) := B (a y-a x) (u y)+g y
  have hB : ContDiff ℝ ∞ B := B.contDiff
  have hδ : ContDiffOn ℝ ∞ (fun y => a y-a x) S := ha.sub contDiffOn_const
  have hr : ContDiffOn ℝ ∞ r S := ((hB.comp_contDiffOn hδ).clm_apply hu).add hg
  have hL : ContDiffOn ℝ ∞ (L ∘ u) S := L.contDiff.comp_contDiffOn hu
  have heq : (fun y => B (a y) (u y)+g y) = (L ∘ u)+r := by
    funext y
    change B (a y) (u y)+g y = B (a x) (u y)+(B (a y-a x) (u y)+g y)
    rw [map_sub,sub_apply]
    abel
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  rw [heq,iteratedFDerivWithin_add_apply ((hL x hx).of_le hm) ((hr x hx).of_le hm) hS hx,
    L.iteratedFDerivWithin_comp_left (hu x hx) hS hx hm]
  rfl

end ChaplyginBlowup
