import ChaplyginBlowup.ClosedLinearSoundTimeRecurrence

/-! Resolve the mean time recurrence into its actual lower-order and
first-order coordinate rows, ready for the total-order product estimate. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Ray

private def embedSoundRow : Option (Fin 3) →
    (AcousticFibre →L[ℝ] AcousticFibre) →L[ℝ] SoundSpatialData →L[ℝ] AcousticFibre
  | none => (compL ℝ SoundSpatialData AcousticFibre AcousticFibre).flip
      (fst ℝ AcousticFibre (Space →L[ℝ] AcousticFibre))
  | some i => (compL ℝ SoundSpatialData AcousticFibre AcousticFibre).flip
      ((ContinuousLinearMap.apply ℝ AcousticFibre (axis i)).comp
        (snd ℝ AcousticFibre (Space →L[ℝ] AcousticFibre)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 10500000 in
theorem closedSoundSpatialOperator_timeSlice_apply {T : ℝ} (hT : 0 < T)
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) (Icc 0 T ×ˢ (univ : Set Space)))
    (j : ℕ) (t : Icc (0:ℝ) T) (x : Space) (u : AcousticFibre) (D : Space →L[ℝ] AcousticFibre) :
    (profileSlabTimeSlice T (closedSoundSpatialOperator A) j t x) (u,D) =
      (profileSlabTimeSlice T (A none) j t x) u +
        ∑ i : Fin 3, (profileSlabTimeSlice T (A (some i)) j t x) (D (axis i)) := by
  let H (i : Option (Fin 3)) : SpaceTime → SoundSpatialData →L[ℝ] AcousticFibre := embedSoundRow i ∘ A i
  have hH (i : Option (Fin 3)) : ContDiffOn ℝ ∞ (H i) (Icc 0 T ×ˢ (univ : Set Space)) := by
    have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := AcousticFibre →L[ℝ] AcousticFibre) (F := SoundSpatialData →L[ℝ] AcousticFibre) (embedSoundRow i)
    exact hL.comp_contDiffOn (hA i)
  have hB : closedSoundSpatialOperator A = fun z => ∑ i, H i z := by
    funext z
    rw [closedSoundSpatialOperator,Fintype.sum_option]
    rfl
  have hRow (i : Option (Fin 3)) : profileSlabTimeSlice T (H i) j t x =
      embedSoundRow i (profileSlabTimeSlice T (A i) j t x) := by
    have he := profileSlabTimeSlice_map (D := Space) (E := AcousticFibre →L[ℝ] AcousticFibre)
      (F := SoundSpatialData →L[ℝ] AcousticFibre) hT (embedSoundRow i) (u := A i) (hA i) j t
    exact congrArg (fun f : Space → SoundSpatialData →L[ℝ] AcousticFibre => f x) he
  have hSlice (i : Option (Fin 3)) : ContDiffOn ℝ ∞ (fun s => H i (s,x)) (Icc 0 T) :=
    (hH i).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs => ⟨hs,mem_univ _⟩)
  have hOrder : (j:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl j
  have hSum : profileSlabTimeSlice T (closedSoundSpatialOperator A) j t x =
      ∑ i, profileSlabTimeSlice T (H i) j t x := by
    rw [hB]
    unfold profileSlabTimeSlice iteratedDerivWithin
    have he := iteratedFDerivWithin_fun_sum_apply (u := (Finset.univ : Finset (Option (Fin 3))))
      (f := fun i (s : ℝ) => H i (s,x)) (i := j)
      (uniqueDiffOn_Icc hT) t.property (fun i _ => ((hSlice i).of_le hOrder) t t.property)
    simpa only [ContinuousMultilinearMap.sum_apply] using
      congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) (SoundSpatialData →L[ℝ] AcousticFibre) =>
        L (fun _ => 1)) he
  rw [hSum]
  simp only [hRow,Fintype.sum_option,add_apply,sum_apply,embedSoundRow,flip_apply,compL_apply,
    comp_apply,ContinuousLinearMap.apply_apply]
  rfl

set_option maxHeartbeats 5800000 in
theorem closedLinearSound_timeRecurrence_rows {T : ℝ} (hT : 0 < T)
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre) (F u : SpaceTime → AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    (∀ i, ContDiffOn ℝ ∞ (A i) S) → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ u S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => u (s,x)) (closedLinearSoundRate A F u (t,x)) I (t:ℝ)) →
    ∀ n (t : I) x, profileSlabTimeSlice T u (n+1) t x = profileSlabTimeSlice T F n t x +
      ∑ j ∈ Finset.range (n+1), n.choose j • ((profileSlabTimeSlice T (A none) j t x)
        (profileSlabTimeSlice T u (n-j) t x) +
        ∑ i : Fin 3, (profileSlabTimeSlice T (A (some i)) j t x)
          (directional (axis i) (profileSlabTimeSlice T u (n-j) t) x)) := by
  intro I S hA hF hu hRate n t x
  rw [closedLinearSound_timeRecurrence hT A F u hA hF hu hRate n t x]
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg (n.choose j • ·)
    (closedSoundSpatialOperator_timeSlice_apply hT A hA j t x _ _)

end ChaplyginBlowup.Acoustic
