import ChaplyginBlowup.SoundProfileClosedMeanSolve
import ChaplyginBlowup.WeightedPhysicalDerivativeL2
import ChaplyginBlowup.OrderedWordCommutatorIdentity

/-! Read the actual time-spatial words from the conjugated mean. The
returned physical norm puts the same weight on the differentiated field. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 14000000 in
theorem profileMean_physicalTimeWord_memLp_le_of_weightedJets {T a R : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (M : SpaceTime → SoundState) (hM : ContDiffOn ℝ ∞ M (Icc 0 T ×ˢ (univ : Set Space)))
    (j m : ℕ) (t : Icc (0:ℝ) T) (q : ℝ) (w : List (Fin 3)) (hw : w.length ≤ m)
    {B : ℝ} (hB : 0 ≤ B) :
    let χ := conjugatingWeight a R
    let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
    let J (l : ℕ) (x : Space) := q • orderedWordJet axis (profileSlabTimeSlice T u j t) x l
    let e (x : Space) := q • energyPairMap ((profileSlabTimeSlice T M j t x).snd,
      (profileSlabTimeSlice T M j t x).fst)
    let μ := densityMeasure fun x => (χ x)^2
    (∀ l ≤ m, MemLp (J l) 2 volume ∧ lpNorm (J l) 2 volume ≤ B) →
    MemLp (orderedDerivative (w.map axis) e) 2 μ ∧
      lpNorm (orderedDerivative (w.map axis) e) 2 μ ≤ (2:ℝ)^(m+4*(m+1)^3)*B := by
  intro χ u J e μ hJ
  let U := profileSlabTimeSlice T u j t
  let V : Space → AcousticFibre := q • U
  have hχ : ContDiff ℝ ∞ (fun z : SpaceTime => χ z.2) := (conjugatingWeight_contDiff a R).comp contDiff_snd
  have hu : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set Space)) := hχ.contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hM.snd.prodMk hM.fst))
  have hU := profileSlabTimeSlice_contDiff hT hu j t
  have hV : ContDiff ℝ ∞ V := hU.const_smul q
  have hRead (x : Space) : V x = χ x • e x := by
    have h := profileMean_weightedTimeSlice_eq (a := a) (R := R) hT M hM j t x
    change q • U x = χ x • e x
    rw [show U x = χ x • energyPairMap ((profileSlabTimeSlice T M j t x).snd,
      (profileSlabTimeSlice T M j t x).fst) from h]
    exact smul_comm q (χ x) _
  apply weighted_orderedDerivative_memLp_le_of_weightedRepresentative ha hUpper hR e V hV hRead m w hw hB
  intro k hk
  let P : FiniteL2Array (Fin k.length → Fin 3) AcousticFibre →L[ℝ] AcousticFibre :=
    PiLp.proj 2 (fun _ : Fin k.length → Fin 3 => AcousticFibre) k.get
  have hWord : orderedDerivative (k.map axis) V = P ∘ J k.length := by
    funext x
    have hMap := orderedDerivative_map isOpen_univ (k.map axis) (q • ContinuousLinearMap.id ℝ AcousticFibre)
      hU.contDiffOn (mem_univ x)
    change orderedDerivative (k.map axis) V x = q • orderedDerivative (List.ofFn (axis ∘ k.get)) U x
    rw [← List.map_ofFn,List.ofFn_get]
    exact hMap
  obtain ⟨hLp,hBound⟩ := hJ k.length hk
  have hPoint (x : Space) : ‖(P ∘ J k.length) x‖ ≤ ‖J k.length x‖ := by
    change ‖J k.length x k.get‖ ≤ ‖J k.length x‖
    exact PiLp.norm_apply_le (J k.length x) k.get
  rw [hWord]
  refine ⟨P.comp_memLp' hLp,?_⟩
  have hNorm := lpNorm_mono_real hLp.norm hPoint
  rw [lpNorm_norm hLp.aestronglyMeasurable] at hNorm
  exact hNorm.trans hBound

end ChaplyginBlowup.Acoustic
