import ChaplyginBlowup.SoundProfileMeanCylinderReadout

/-! Transfer the actual whole-space mean estimates to the same
physical period cylinder used by the next level of the recursion. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

set_option maxHeartbeats 7800000 in
theorem profileMean_cylinderMixedWords_of_physical
    {T a R A r D : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hD : 0 ≤ D)
    (M : SpaceTime → SoundState) (q : ℕ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let μ := densityMeasure (fun x : Space => (conjugatingWeight a R x)^2)
    let F : SoundProfile := M ∘ Prod.fst
    ContDiffOn ℝ ∞ M S →
    (∀ (t : I) j, j ≤ q → ∀ l,
      let K (x : Space) := orderedWordJet axis
        (fun y => soundFibreEquiv (profileSlabTimeSlice T M j t y)) x l
      let B := D*weight (l+j) A r
      MemLp K 2 μ ∧ lpNorm K 2 μ ≤ B ∧ ∀ x, ‖K x‖ ≤ B) →
    ContDiffOn ℝ ∞ F Ω ∧
    ∀ (t : I) j, j ≤ q → ∀ l,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre F) j t l
      let B := D*weight (l+j) A r
      MemLp J 2 (profileCylinderMeasure a R) ∧
      lpNorm J 2 (profileCylinderMeasure a R) ≤ Real.sqrt (2*Real.pi)*B ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ B ∧
      ∀ z, ‖J z‖ ≤ B := by
  intro I S Ω μ F hM hPhys
  have hF : ContDiffOn ℝ ∞ F Ω := hM.comp contDiff_fst.contDiffOn (fun _ hz => hz.1)
  refine ⟨hF,?_⟩
  intro t j hj l J B
  have hJ : J = fun z => orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (fun s : ℝ × (Space × ℝ) => soundFibreEquiv (M (s.1,s.2.1))) j t) z l := by
    funext z
    change (1:ℝ) • orderedWordJet _ _ z l = _
    rw [one_smul]
    rfl
  obtain ⟨hNorm,hL2⟩ := profileMean_cylinderTimeArray_bounds (a := a) (R := R) hT M hM j l t
  obtain ⟨hK₂,hSize,hPoint⟩ := hPhys t j hj l
  obtain ⟨hMem,hRead⟩ := hL2 hK₂
  have hBound (z : Space × ℝ) : ‖J z‖ ≤ B := by
    rw [hJ,hNorm]
    exact hPoint z.1
  have hCont : Continuous J := by
    have hSmooth := profileSlabTimeSlice_contDiff hT (profileSoundFibre_contDiffOn hF) j t
    exact continuous_orderedWordJet_smul transverseLabelAngleAxis 1 hSmooth l
  have hSup : MemLp J ∞ (profileCylinderMeasure 0 R) :=
    memLp_top_of_bound hCont.aestronglyMeasurable B (Filter.Eventually.of_forall hBound)
  have hB : 0 ≤ B := by
    dsimp only [B,weight]
    positivity
  have hNormTop : lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ B := by
    rw [← toReal_eLpNorm hSup.aestronglyMeasurable]
    apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hB)
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    exact Filter.Eventually.of_forall fun z => by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hBound z)
  refine ⟨hJ.symm ▸ hMem,?_,hSup,hNormTop,hBound⟩
  rw [hJ,hRead]
  exact mul_le_mul_of_nonneg_left hSize (Real.sqrt_nonneg _)

end ChaplyginBlowup.Acoustic
