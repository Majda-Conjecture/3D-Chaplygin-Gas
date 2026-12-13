import ChaplyginBlowup.SeedFlowDistortion
import ChaplyginBlowup.FiniteFlowJacobianBoundsFromSuprema

/-! The flow bound in the manuscript uses actual forward and inverse maps.
The same initialized paths and their first derivative bounds supply the
essential suprema used in the weighted displacement estimates. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem seed_flow_distortion_of_actual_maps {f : Flow} {T K B : ℝ}
    (hK : 1 ≤ K) (cost : Real.log K ≤ B) (Φ : ℝ → Space ≃ₜ Space)
    (initial : ∀ x, Φ 0 x = x) :
    let I := Icc (0:ℝ) T
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    (∀ (t : I) x, HasDerivWithinAt (fun s => Φ s x) (f.v t (Φ t x)) I (t:ℝ)) →
    ContDiffOn ℝ ∞ X (I ×ˢ (univ : Set Space)) →
    ContDiffOn ℝ ∞ Y (I ×ˢ (univ : Set Space)) →
    (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
    HasSeedFlowDistortion f T B := by
  intro I X Y rate smoothX smoothY distortion
  have fwd (t : I) : Differentiable ℝ (Φ t : Space → Space) :=
    (smoothX.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)).differentiable (by simp)
  have inv (t : I) : Differentiable ℝ ((Φ t).symm : Space → Space) :=
    (smoothY.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)).differentiable (by simp)
  exact ⟨K,X,Y,hK,cost,initial,rate,fun t _ x => (Φ t).apply_symm_apply x,
    forward_inverse_essSup_of_flowJacobian_bounds Φ fwd inv distortion⟩

end ChaplyginBlowup.Seed
