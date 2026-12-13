import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed

/-! The exact frozen-parameter difference identity identifies the local
solution map. A small coefficient difference is invertible in the same
trace norm and preserves the original solution map. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup

variable {D H X Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 8900000 in
theorem contDiffOn_of_frozen_parameter_difference {O : Set D} (hO : IsOpen O)
    (B : D → H) (M : D → X →L[ℝ] Y) (K : D → H →L[ℝ] (Y →L[ℝ] Y))
    (hB : ContDiffOn ℝ ∞ B O)
    (hDiff : ∀ x ∈ O, ∀ y ∈ O, M y-M x = (K x (B y-B x)).comp (M y)) :
    ContDiffOn ℝ ∞ M O := by
  intro x hx
  let J (y : D) := K x (B y-B x)
  let N (y : D) := 1-J y
  have hNx : N x = 1 := by simp [N,J]
  have hBAt := hB.contDiffAt (hO.mem_nhds hx)
  have hJ : ContDiffAt ℝ ∞ J x :=
    (K x).contDiff.contDiffAt.comp x (hBAt.sub contDiffAt_const)
  have hN : ContDiffAt ℝ ∞ N x := contDiffAt_const.sub hJ
  have hInv : ContDiffAt ℝ ∞ Ring.inverse (N x) := by
    rw [hNx]
    exact contDiffAt_ringInverse (𝕜 := ℝ) (R := Y →L[ℝ] Y) (n := ∞) 1
  have hSmooth : ContDiffAt ℝ ∞ (fun y => (Ring.inverse (N y)).comp (M x)) x :=
    (hInv.comp x hN).clm_comp contDiffAt_const
  have hSmall : ∀ᶠ y in 𝓝 x, ‖J y‖ < 1 := by
    have hlt : ‖J x‖ < 1 := by simp [J]
    exact hJ.continuousAt.norm.eventually (gt_mem_nhds hlt)
  have hEq : (fun y => (Ring.inverse (N y)).comp (M x)) =ᶠ[𝓝 x] M := by
    filter_upwards [hO.mem_nhds hx,hSmall] with y hy hsmall
    have hUnit : IsUnit (N y) := isUnit_one_sub_of_norm_lt_one hsmall
    have hAt : (N y).comp (M y) = M x := by
      change (ContinuousLinearMap.id ℝ Y-J y).comp (M y) = _
      rw [sub_comp,id_comp,← hDiff x hx y hy,sub_sub_cancel]
    rw [← hAt,← comp_assoc]
    change ((Ring.inverse (N y))*(N y)).comp (M y) = M y
    rw [Ring.inverse_mul_cancel _ hUnit,one_def,id_comp]
  exact (hSmooth.congr_of_eventuallyEq hEq.symm).contDiffWithinAt

end ChaplyginBlowup
