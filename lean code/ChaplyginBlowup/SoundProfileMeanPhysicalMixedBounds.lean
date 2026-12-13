import ChaplyginBlowup.SoundProfileMeanPhysicalTimeSup
import ChaplyginBlowup.SoundProfileMeanPhysicalTimeWords
import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget

/-! Read both norms of the same physical mixed word at the radius used
in the conjugated recurrence. The weight is placed after differentiation. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 11200000 in
theorem profileMean_physicalTimeWord_bounds_of_totalWeight {T a R A r H : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hH : 0 ≤ H)
    (M : SpaceTime → SoundState) (hM : ContDiffOn ℝ ∞ M (Icc 0 T ×ˢ (univ : Set Space)))
    (j m b : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) (w : List (Fin 3)) (hw : w.length ≤ m) :
    let χ := conjugatingWeight a R
    let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
    let J (l : ℕ) (x : Space) := q • orderedWordJet axis (profileSlabTimeSlice T u j t) x l
    let e (x : Space) := q • energyPairMap ((profileSlabTimeSlice T M j t x).snd,(profileSlabTimeSlice T M j t x).fst)
    let μ := densityMeasure fun x => (χ x)^2
    let C := (2:ℝ)^(m+4*(m+1)^3)*(H*weight (m+j+b) A r)
    (∀ l ≤ m, MemLp (J l) 2 volume ∧ lpNorm (J l) 2 volume ≤ H*weight (l+j+b) A r ∧
      ∀ x, ‖J l x‖ ≤ H*weight (l+j+b) A r) →
    (MemLp (orderedDerivative (w.map axis) e) 2 μ ∧ lpNorm (orderedDerivative (w.map axis) e) 2 μ ≤ C) ∧
      ∀ x, χ x*‖orderedDerivative (w.map axis) e x‖ ≤ C ∧ ‖orderedDerivative (w.map axis) e x‖ ≤ C := by
  intro χ u J e μ C hJ
  let B := H*weight (m+j+b) A r
  have hB : 0 ≤ B := by dsimp only [B,weight]; positivity
  have hMon (l : ℕ) (hl : l ≤ m) : H*weight (l+j+b) A r ≤ B :=
    mul_le_mul_of_nonneg_left (weight_mono_order hA hr (by omega)) hH
  refine ⟨profileMean_physicalTimeWord_memLp_le_of_weightedJets hT ha hUpper hR M hM j m t q w hw hB
    (fun l hl => ⟨(hJ l hl).1,(hJ l hl).2.1.trans (hMon l hl)⟩),?_⟩
  intro x
  exact profileMean_physicalTimeWord_sup_le_of_weightedJets hT ha hUpper hR M hM j m t q w hw hB x
    (fun l hl => ((hJ l hl).2.2 x).trans (hMon l hl))

end ChaplyginBlowup.Acoustic
