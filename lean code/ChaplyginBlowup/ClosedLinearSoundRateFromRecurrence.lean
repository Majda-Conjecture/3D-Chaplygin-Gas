import ChaplyginBlowup.ClosedLinearSoundTimeRecurrence

/-! Recover the closed equation from the first time grade of the same
smooth representative. This lets the physical inverse's published time
recurrence drive quantitative bounds without reselecting the mean. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
theorem closedLinearSound_hasDerivWithinAt_of_firstTimeGrade {T : ℝ}
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (F u : SpaceTime → AcousticFibre)
    (hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T) (x : Space)
    (hFirst : profileSlabTimeSlice T u 1 t x = profileSlabTimeSlice T F 0 t x +
      ∑ j ∈ Finset.range (0+1), (0:ℕ).choose j • (profileSlabTimeSlice T (closedSoundSpatialOperator A) j t x)
        (profileSlabTimeSlice T u (0-j) t x,fderiv ℝ (profileSlabTimeSlice T u (0-j) t) x)) :
    HasDerivWithinAt (fun s => u (s,x)) (closedLinearSoundRate A F u (t,x)) (Icc 0 T) t := by
  have hPath : ContDiffOn ℝ ∞ (fun s => u (s,x)) (Icc 0 T) :=
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hDiff := (hPath.differentiableOn (by simp) t t.property).hasDerivWithinAt
  have hZero : profileSlabTimeSlice T u 0 t = fun y => u (t,y) := by
    funext y
    simp only [profileSlabTimeSlice,iteratedDerivWithin_zero]
  have hFirst' : derivWithin (fun s => u (s,x)) (Icc 0 T) t = closedLinearSoundRate A F u (t,x) := by
    rw [closedLinearSoundRate_eq_operator]
    simpa only [hZero,profileSlabTimeSlice,iteratedDerivWithin_one,iteratedDerivWithin_zero,
      zero_add,Finset.sum_range_one,Nat.choose_zero_right,one_nsmul,Nat.zero_sub,soundSpatialData] using hFirst
  exact hFirst' ▸ hDiff

end ChaplyginBlowup.Acoustic
