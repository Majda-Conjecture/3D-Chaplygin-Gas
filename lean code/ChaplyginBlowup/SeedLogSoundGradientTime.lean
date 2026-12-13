import ChaplyginBlowup.ClosedSlabSpatialJacobianTime

/-! The differentiated logarithmic sound-speed coefficient is read
from its original spatial Jacobian on the whole closed slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

def seedLogSoundGradient (c : SpaceTime → ℝ) (z : SpaceTime) : Space →L[ℝ] ℝ :=
  (c z)⁻¹ • fderiv ℝ (fun x => c (z.1,x)) z.2

set_option maxHeartbeats 13500000 in
theorem seedLogSoundGradient_time_rate {T : ℝ} (hT : 0 < T) {c : SpaceTime → ℝ} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let cₜ (z : SpaceTime) := fderivWithin ℝ c S z (1,0)
    ContDiffOn ℝ ∞ c S → (∀ z ∈ S, c z ≠ 0) →
    ContDiffOn ℝ ∞ (seedLogSoundGradient c) S ∧
    ∀ z ∈ S, fderivWithin ℝ (seedLogSoundGradient c) S z (1,0) =
      (c z)⁻¹ • (fderiv ℝ (fun x => cₜ (z.1,x)) z.2-cₜ z • seedLogSoundGradient c z) := by
  intro S cₜ hc hC
  let Q := seedLogSoundGradient c
  let J (z : SpaceTime) := fderiv ℝ (fun x => c (z.1,x)) z.2
  obtain ⟨hJ,hJt⟩ := closedSlab_spatialJacobian_time_derivative hT hc
  have hQ : ContDiffOn ℝ ∞ Q S := (hc.inv hC).smul hJ
  refine ⟨hQ,?_⟩
  intro z hz
  have hS : UniqueDiffWithinAt ℝ S z := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) z hz
  have hRep : EqOn (fun y => c y • Q y) J S := by
    intro y hy
    change c y • ((c y)⁻¹ • J y) = J y
    rw [smul_smul,mul_inv_cancel₀ (hC y hy),one_smul]
  have h := fderivWithin_congr (𝕜 := ℝ) hRep (hRep hz)
  rw [fderivWithin_fun_smul hS ((hc.differentiableOn (by simp)) z hz)
    ((hQ.differentiableOn (by simp)) z hz)] at h
  have hRead := congrArg (fun L : SpaceTime →L[ℝ] (Space →L[ℝ] ℝ) => L (1,0)) h
  simp only [add_apply,smul_apply,smulRight_apply] at hRead
  have hEq : fderiv ℝ (fun x => cₜ (z.1,x)) z.2 =
      c z • (fderivWithin ℝ Q S z) (1,0)+cₜ z • Q z := by
    rw [← hJt z hz,← hRead]
  change (fderivWithin ℝ Q S z) (1,0) =
    (c z)⁻¹ • (fderiv ℝ (fun x => cₜ (z.1,x)) z.2-cₜ z • Q z)
  rw [hEq,add_sub_cancel_right,smul_smul,inv_mul_cancel₀ (hC z hz),one_smul]

end ChaplyginBlowup.Seed
