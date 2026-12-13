import ChaplyginBlowup.FixedProjectionCompressionInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Smooth parameter dependence belongs to the same fixed-projection
solution by uniqueness on the original closed subspace. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Variational

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 9000000 in
theorem fixedProjection_contDiffOn_of_equation
    (W : Submodule ℝ H) [CompleteSpace W] {O : Set D} {n : ℕ∞ω} {κ : ℝ} (hκ : 0 < κ)
    (A : D → H →L[ℝ] H) (g w : D → H)
    (hA : ContDiffOn ℝ n A O) (hg : ContDiffOn ℝ n g O)
    (hCo : ∀ x ∈ O, ∀ u ∈ W, κ*‖u‖^2 ≤ ⟪A x u,u⟫)
    (hW : ∀ x ∈ O, w x ∈ W ∧ W.starProjection (A x (w x)) = W.starProjection (g x)) :
    ContDiffOn ℝ n w O := by
  let C := fixedProjectionCompression W
  let B (x : D) := C (A x)
  let P := W.orthogonalProjectionOnto
  let D₀ (x : D) := Ring.inverse (B x)
  let u (x : D) := D₀ x (P (g x))
  have hC := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := H →L[ℝ] H) (F := W →L[ℝ] W) C
  have hB : ContDiffOn ℝ n B O :=
    ContDiff.comp_contDiffOn (f := A) (g := fun a : H →L[ℝ] H => C a) hC hA
  have hUnit (x : D) (hx : x ∈ O) : IsUnit (B x) :=
    (fixedProjectionCompression_isUnit_and_inverse_bound W (A x) hκ (hCo x hx)).1
  have hD : ContDiffOn ℝ n D₀ O := by
    intro x hx
    obtain ⟨b,hb⟩ := hUnit x hx
    have hIb := contDiffAt_ringInverse (𝕜 := ℝ) (R := W →L[ℝ] W) (n := n) b
    have hI : ContDiffAt ℝ n (Ring.inverse : (W →L[ℝ] W) → (W →L[ℝ] W)) (B x) := hb ▸ hIb
    exact hI.comp_contDiffWithinAt x (hB x hx)
  have hu : ContDiffOn ℝ n u O := hD.clm_apply (P.contDiff.comp_contDiffOn hg)
  have huw : ContDiffOn ℝ n (fun x => W.subtypeL (u x)) O :=
    W.subtypeL.contDiff.comp_contDiffOn hu
  apply huw.congr
  intro x hx
  let w₀ : W := ⟨w x,(hW x hx).1⟩
  have hEq : B x w₀ = P (g x) := Subtype.ext (hW x hx).2
  have hLeft := Ring.inverse_mul_cancel (B x) (hUnit x hx)
  have hE := congrArg (fun L : W →L[ℝ] W => L w₀) hLeft
  change D₀ x (B x w₀) = w₀ at hE
  rw [hEq] at hE
  exact congrArg Subtype.val hE.symm

end ChaplyginBlowup.Variational
