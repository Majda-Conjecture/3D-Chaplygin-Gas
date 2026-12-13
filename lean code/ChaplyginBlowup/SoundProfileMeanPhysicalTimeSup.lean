import ChaplyginBlowup.SoundProfileClosedMeanSolve
import ChaplyginBlowup.WeightedPhysicalDerivativeWords
import ChaplyginBlowup.OrderedWordCommutatorIdentity

/-! Return pointwise estimates for the actual mean words, with and without
the spatial weight multiplying the already differentiated field. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 13400000 in
theorem profileMean_physicalTimeWord_sup_le_of_weightedJets {T a R : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (M : SpaceTime → SoundState) (hM : ContDiffOn ℝ ∞ M (Icc 0 T ×ˢ (univ : Set Space)))
    (j m : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) (w : List (Fin 3)) (hw : w.length ≤ m)
    {B : ℝ} (hB : 0 ≤ B) (x : Space) :
    let χ := conjugatingWeight a R
    let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
    let J (l : ℕ) := q • orderedWordJet axis (profileSlabTimeSlice T u j t) x l
    let e (y : Space) := q • energyPairMap ((profileSlabTimeSlice T M j t y).snd,
      (profileSlabTimeSlice T M j t y).fst)
    (∀ l ≤ m, ‖J l‖ ≤ B) →
    χ x*‖orderedDerivative (w.map axis) e x‖ ≤ (2:ℝ)^(m+4*(m+1)^3)*B ∧
      ‖orderedDerivative (w.map axis) e x‖ ≤ (2:ℝ)^(m+4*(m+1)^3)*B := by
  intro χ u J e hJ
  let U := profileSlabTimeSlice T u j t
  let V : Space → AcousticFibre := q • U
  have hχ : ContDiff ℝ ∞ (fun z : SpaceTime => χ z.2) := (conjugatingWeight_contDiff a R).comp contDiff_snd
  have hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set Space)) := hχ.contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hM.snd.prodMk hM.fst))
  have hU := profileSlabTimeSlice_contDiff hT hu j t
  have hV : ContDiff ℝ ∞ V := hU.const_smul q
  have hRead (y : Space) : V y = χ y • e y := by
    have h := profileMean_weightedTimeSlice_eq (a := a) (R := R) hT M hM j t y
    change q • U y = χ y • e y
    rw [show U y = χ y • energyPairMap ((profileSlabTimeSlice T M j t y).snd,
      (profileSlabTimeSlice T M j t y).fst) from h]
    exact smul_comm q (χ y) _
  have hBound (v : List (Fin 3)) (hv : v.length ≤ m) : ‖orderedDerivative (v.map axis) V x‖ ≤ B := by
    have hMap := orderedDerivative_map isOpen_univ (v.map axis) (q • ContinuousLinearMap.id ℝ AcousticFibre)
      hU.contDiffOn (mem_univ x)
    have hGet : orderedDerivative (v.map axis) V x = J v.length v.get := by
      change orderedDerivative (v.map axis) V x = q • orderedDerivative (List.ofFn (axis ∘ v.get)) U x
      rw [← List.map_ofFn,List.ofFn_get]
      exact hMap
    rw [hGet]
    exact (PiLp.norm_apply_le (J v.length) v.get).trans (hJ v.length hv)
  have hWeighted := weighted_orderedDerivative_le_of_weightedRepresentative ha hUpper hR e V hV hRead m w hw x hB hBound
  have hχ₁ : 1 ≤ χ x := by
    unfold χ conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
  exact ⟨hWeighted,(le_mul_of_one_le_left (norm_nonneg _) hχ₁).trans hWeighted⟩

end ChaplyginBlowup.Acoustic
