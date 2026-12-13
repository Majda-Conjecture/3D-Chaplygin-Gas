import ChaplyginBlowup.ClosedSlabOrderedCalculus

/-! Identify the time derivative of the spatial Jacobian on both
closed time faces using the actual mixed derivatives on the slab. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 11200000 in
theorem closedSlab_spatialJacobian_time_derivative {T : ℝ} (hT : 0 < T)
    {a : SpaceTime → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let J (z : SpaceTime) := fderiv ℝ (fun x => a (z.1,x)) z.2
    let Da (z : SpaceTime) := fderivWithin ℝ a S z (1,0)
    ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ J S ∧
    ∀ z ∈ S, fderivWithin ℝ J S z (1,0) = fderiv ℝ (fun x => Da (z.1,x)) z.2 := by
  intro S J Da ha
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hJr (z : SpaceTime) (hz : z ∈ S) :
      J z = (fderivWithin ℝ a S z).comp (inr ℝ ℝ Space) :=
    fderiv_spaceSlice (ha.differentiableOn (by simp)) hz.1 z.2
  have hJ : ContDiffOn ℝ ∞ J S := by
    apply ((ha.fderivWithin hS (m := ∞) (by simp)).clm_comp
      (contDiffOn_const (c := inr ℝ ℝ Space))).congr
    exact hJr
  have hDa : ContDiffOn ℝ ∞ Da S :=
    (ha.fderivWithin hS (m := ∞) (by simp)).clm_apply contDiffOn_const
  refine ⟨hJ,?_⟩
  intro z hz
  apply ContinuousLinearMap.ext
  intro u
  let L := ContinuousLinearMap.apply ℝ E u
  let Au (q : SpaceTime) := fderivWithin ℝ a S q (0,u)
  have hL : EqOn (L ∘ J) Au S := by
    intro q hq
    change J q u = _
    rw [hJr q hq]
    rfl
  have he := (L.hasFDerivAt.comp_hasFDerivWithinAt z
    (hJ.differentiableOn (by simp) z hz).hasFDerivWithinAt).fderivWithin (hS z hz)
  change L (fderivWithin ℝ J S z (1,0)) = _
  rw [← comp_apply,← he,fderivWithin_congr hL (hL hz)]
  have h := orderedDerivativeWithin_slab_directional hT [(1,0)] (0,u) ha hz
  change fderivWithin ℝ Au S z (1,0) = fderivWithin ℝ Da S z (0,u) at h
  rw [h, fderiv_spaceSlice (hDa.differentiableOn (by simp)) hz.1]
  rfl

end ChaplyginBlowup.Acoustic
