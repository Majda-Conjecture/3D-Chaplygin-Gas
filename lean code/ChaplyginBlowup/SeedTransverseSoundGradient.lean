import ChaplyginBlowup.SeedGevreySpatialShift
import ChaplyginBlowup.SeedGevreySpatialLinear

/-! The gradient term in the projected longitudinal force at a fixed time. -/
noncomputable section
open Set ContinuousLinearMap Finset
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem SpatialGevreyL2.spatial_gradient {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hF : SpatialGevreyL2 f A R) :
    let P (i : Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
    SpatialGevreyL2 (gradient f) (∑ i, ‖P i‖*(4*R*A)) (4*R) := by
  intro P
  have hD (i : Fin 3) : ContDiff ℝ ∞ (ChaplyginBlowup.directional (axis i) f) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hf.contDiffOn)
  have he : gradient f = fun x => ∑ i : Fin 3, P i (ChaplyginBlowup.directional (axis i) f x) := by
    funext x
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (gradient f x)]
    apply sum_congr rfl
    intro i _
    change _ = fderiv ℝ f x (axis i) • axis i
    rw [← inner_gradient_left,Newtonian.inner_axis]
    simp only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]
  rw [he]
  exact SpatialGevreyL2.finset_sum univ
    (fun i _ => (P i).contDiff.comp (hD i))
    (fun i _ => (hF.directional hf hA hR i).postcomp (hD i) (P i))

/-- Multiplying by the background sound speed and taking a spatial derivative
preserves both factors of the Mach number in the longitudinal sound amplitude. -/
theorem transverse_soundProduct_gradient_grade {c s : Space → ℝ}
    (hc : ContDiff ℝ ∞ c) (hs : ContDiff ℝ ∞ s) {A B μ R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hcG : SpatialGevreySup c A R) (hsG : SpatialGevreyL2 s (B*μ^2) R) :
    let P (i : Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
    let M := lsmul ℝ ℝ (E := ℝ)
    SpatialGevreyL2 (gradient (fun x => c x*s x))
      ((∑ i, ‖P i‖*(4*(2*R)*(‖M‖*A*B)))*μ^2) (4*(2*R)) := by
  intro P M
  have h := SpatialGevreyL2.bilinear M hc hs hA (mul_nonneg hB (sq_nonneg μ)) hR hcG hsG
  change SpatialGevreyL2 (fun x => c x*s x) (‖M‖*A*(B*μ^2)) (2*R) at h
  convert h.spatial_gradient (hc.mul hs) (by positivity) (by positivity) using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

end ChaplyginBlowup.Seed
