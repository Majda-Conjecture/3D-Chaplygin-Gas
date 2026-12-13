import ChaplyginBlowup.FixedProjectionCompressionInverse
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The difference and derivative of the selected solution satisfy the
same fixed-carrier equation with the exact coefficient difference term. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology
namespace ChaplyginBlowup.Variational

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 10000000 in
theorem exists_fixedProjection_parameterDerivative
    (W : Submodule ℝ H) [CompleteSpace W] {O : Set D} (hO : IsOpen O) {κ : ℝ} (hκ : 0 < κ)
    (A : D → H →L[ℝ] H) (g : D → H)
    (hA : DifferentiableOn ℝ A O) (hg : DifferentiableOn ℝ g O)
    (hCo : ∀ x ∈ O, ∀ u ∈ W, κ*‖u‖^2 ≤ ⟪A x u,u⟫) :
    let C := fixedProjectionCompression W
    let P := W.orthogonalProjectionOnto
    let B := C ∘ A
    ∃ u : D → W,
      (∀ x ∈ O, B x (u x) = P (g x)) ∧
      (∀ x ∈ O, ∀ y ∈ O, u y-u x = (Ring.inverse (B x))
        (P (g y-g x)-(B y-B x) (u y))) ∧
      ∀ x ∈ O, HasFDerivAt u
        ((Ring.inverse (B x)).comp
          (P.comp (fderiv ℝ g x)-((C.comp (fderiv ℝ A x)).flip (u x)))) x := by
  intro C P B
  have hUnit (x : D) (hx : x ∈ O) : IsUnit (B x) :=
    (fixedProjectionCompression_isUnit_and_inverse_bound W (A x) hκ (hCo x hx)).1
  let u (x : D) := (Ring.inverse (B x)) (P (g x))
  have hRight (x : D) (hx : x ∈ O) : (B x).comp (Ring.inverse (B x)) = .id ℝ W :=
    Ring.mul_inverse_cancel (B x) (hUnit x hx)
  have hLeft (x : D) (hx : x ∈ O) : (Ring.inverse (B x)).comp (B x) = .id ℝ W :=
    Ring.inverse_mul_cancel (B x) (hUnit x hx)
  have hEq (x : D) (hx : x ∈ O) : B x (u x) = P (g x) :=
    congrArg (fun L : W →L[ℝ] W => L (P (g x))) (hRight x hx)
  refine ⟨u,hEq,?_,?_⟩
  · intro x hx y hy
    have hd : B x (u y-u x) = P (g y-g x)-(B y-B x) (u y) := by
      simp only [map_sub,sub_apply,hEq x hx,hEq y hy]
      abel
    have he := congrArg (fun z : W => (Ring.inverse (B x)) z) hd
    rw [show (Ring.inverse (B x)) (B x (u y-u x)) = u y-u x from
      congrArg (fun L : W →L[ℝ] W => L (u y-u x)) (hLeft x hx)] at he
    exact he
  · intro x hx
    have hNear : O ∈ 𝓝 x := hO.mem_nhds hx
    have hCd : HasFDerivAt (fun A₀ : H →L[ℝ] H => C A₀) C (A x) := C.hasFDerivAt
    have hAd : HasFDerivAt A (fderiv ℝ A x) x := ((hA x hx).differentiableAt hNear).hasFDerivAt
    have hBD := HasFDerivAt.comp (𝕜 := ℝ) (f := A) (f' := fderiv ℝ A x)
      (g := fun A₀ : H →L[ℝ] H => C A₀) (g' := C) x hCd hAd
    have hBd : HasFDerivAt B (C.comp (fderiv ℝ A x)) x := by
      simpa only [B,Function.comp_def] using hBD
    have hGd : HasFDerivAt (P ∘ g) (P.comp (fderiv ℝ g x)) x :=
      P.hasFDerivAt.comp x ((hg x hx).differentiableAt hNear).hasFDerivAt
    have hInv := differentiableAt_inverse (𝕜 := ℝ) (R := W →L[ℝ] W) (x := B x) (hUnit x hx)
    have hId : DifferentiableAt ℝ (fun z => Ring.inverse (B z)) x :=
      DifferentiableAt.comp (𝕜 := ℝ) (f := B) (g := Ring.inverse) x hInv hBd.differentiableAt
    have hu : DifferentiableAt ℝ u x := hId.clm_apply hGd.differentiableAt
    have hPd := hBd.clm_apply hu.hasFDerivAt
    have hRhs : HasFDerivAt (fun z => B z (u z)) (P.comp (fderiv ℝ g x)) x :=
      hGd.congr_of_eventuallyEq (Filter.Eventually.mono hNear hEq)
    have hDifferentiated :
        (B x).comp (fderiv ℝ u x)+((C.comp (fderiv ℝ A x)).flip (u x)) =
          P.comp (fderiv ℝ g x) := hPd.fderiv.symm.trans hRhs.fderiv
    have hSolved : (B x).comp (fderiv ℝ u x) =
        P.comp (fderiv ℝ g x)-((C.comp (fderiv ℝ A x)).flip (u x)) :=
      eq_sub_of_add_eq hDifferentiated
    rw [← hSolved,← comp_assoc,hLeft x hx,id_comp]
    exact hu.hasFDerivAt

end ChaplyginBlowup.Variational
