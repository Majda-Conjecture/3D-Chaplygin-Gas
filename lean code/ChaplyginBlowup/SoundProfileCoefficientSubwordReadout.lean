import ChaplyginBlowup.ProfileTotalJetProduct
import ChaplyginBlowup.ClosedSlabMixedOrderedTimeSlice
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! Read each coefficient subword from the actual finite time-slice
derivative tensor. Unit Cartesian vectors add no radius cost. -/

noncomputable section

open Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

theorem closedProfile_coefficient_subword_of_totalJetBound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T A r H : ℝ} {N k m : ℕ}
    (hT : 0 < T) (hr : 0 ≤ r) (hk : k ≤ N) (u : SpaceTime → E)
    (G : ℕ → ℝ) (hG : ∀ j ≤ k, G j ≤ H)
    (t : Icc (0:ℝ) T) (x : Space) (b : Fin m → Fin 3) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let dirs := ((List.ofFn (axis ∘ b)).map fun e => (0,e))++List.replicate k ((1,0):SpaceTime)
    ContDiffOn ℝ ∞ u S → ProfileTotalJetBound T u N 0 A r G →
    ∀ v : List SpaceTime, v.Sublist dirs → ‖orderedDerivativeWithin S v u (t,x)‖ ≤ H*weight v.length A r := by
  intro S dirs hSmooth hBound v hv
  have hDirs : dirs = (List.ofFn b).map (fun j : Fin 3 => ((0,axis j):SpaceTime))++
      List.replicate k ((1,0):SpaceTime) := by
    simp only [dirs,List.map_ofFn]
    rfl
  rw [hDirs] at hv
  obtain ⟨left,right,hSplit,hLeft,hRight⟩ := List.sublist_append_iff.mp hv
  obtain ⟨ids,_,hL⟩ := List.sublist_map_iff.mp hLeft
  obtain ⟨j,hj,hR⟩ := List.sublist_replicate_iff.mp hRight
  have hD : v = ((ids.map axis).map fun d => (0,d))++List.replicate j ((1,0):SpaceTime) := by
    simp only [hSplit,hL,hR,List.map_map,Function.comp_def]
  have hLen : v.length = ids.length+j := by
    rw [hSplit,hL,hR,List.length_append,List.length_map,List.length_replicate]
  rw [hLen,hD,orderedDerivativeWithin_mixedWord_eq_slice hT hSmooth (ids.map axis) j t x]
  let f := profileSlabTimeSlice T u j t
  let dirs' (i : Fin ids.length) := axis (ids.get i)
  have hList : List.ofFn dirs' = ids.map axis := by
    change List.ofFn (axis ∘ ids.get) = _
    rw [← List.map_ofFn,List.ofFn_get]
  rw [← hList,← iteratedFDeriv_apply_directionWord ids.length dirs' (profileSlabTimeSlice_contDiff hT hSmooth j t)]
  have hNorm : (∏ i, ‖dirs' i‖) = 1 := by simp [dirs',axis,PiLp.norm_single]
  have hW : 0 ≤ weight (ids.length+j) A r := by unfold weight; positivity
  have hOp := (iteratedFDeriv ℝ ids.length f x).le_opNorm dirs'
  rw [hNorm,mul_one] at hOp
  exact hOp.trans ((by simpa only [Nat.add_zero] using hBound t j (hj.trans hk) x ids.length :
    ‖iteratedFDeriv ℝ ids.length f x‖ ≤ G j*weight (ids.length+j) A r).trans
    (mul_le_mul_of_nonneg_right (hG j hj) hW))

end ChaplyginBlowup.Acoustic
