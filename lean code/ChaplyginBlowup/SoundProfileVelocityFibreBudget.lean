import ChaplyginBlowup.SoundProfileAcousticTransverseBudget

/-! Transfer a transverse velocity array to the four-component sound
array with its pressure component equal to zero. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

theorem memLp_soundVelocityProfileWord_le {T : ℝ} (hT : 0 < T)
    (κ : SpaceTime × ℝ → Space) (t : Icc (0:ℝ) T) (j m : ℕ) (q : ℝ)
    {p : ℝ≥0∞} {μ : Measure (Space × ℝ)} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := transverseLabelAngleAxis
    let u (z : ℝ × (Space × ℝ)) := κ ((z.1,z.2.1),z.2.2)
    let V (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let U := profileSlabTimeWordJet d q u j t m
    let W := profileSlabTimeWordJet d q (profileSoundFibre V) j t m
    ContDiffOn ℝ ∞ κ Ω → MemLp U p μ →
    MemLp W p μ ∧ lpNorm W p μ ≤ lpNorm U p μ := by
  intro S Ω d u V U W hκ hU
  let L := soundFibreEquiv.toContinuousLinearMap.comp (inl ℝ Space ℝ)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    change ‖energyPairMap (0,x)‖ ≤ 1*‖x‖
    rw [one_mul,WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0:ℝ)‖^2+‖x‖^2) ≤ ‖x‖
    simp
  have hΛ : ContDiffOn ℝ ∞ u (Icc 0 T ×ˢ (univ : Set (Space × ℝ))) := by
    have hLift : ContDiff ℝ ∞ (fun z : ℝ × (Space × ℝ) => ((z.1,z.2.1),z.2.2)) :=
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
    exact hκ.comp hLift.contDiffOn (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
  have hW : ContDiffOn ℝ ∞ (profileSoundFibre V) (Icc 0 T ×ˢ (univ : Set (Space × ℝ))) :=
    profileSoundFibre_contDiffOn (hκ.prodMk contDiffOn_const)
  have hSmooth := profileSlabTimeSlice_contDiff hT hΛ j t
  have hMap := profileSlabTimeSlice_map hT L hΛ j t
  have hCont : Continuous W :=
    continuous_orderedWordJet_smul d q (profileSlabTimeSlice_contDiff hT hW j t) m
  have hPoint (x : Space × ℝ) : ‖W x‖ ≤ ‖U x‖ := by
    change ‖q • orderedWordJet d (profileSlabTimeSlice T (L ∘ u) j t) x m‖ ≤
      ‖q • orderedWordJet d (profileSlabTimeSlice T u j t) x m‖
    rw [hMap,norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_orderedWordJet_map_le d L hSmooth m x).trans (mul_le_of_le_one_left (norm_nonneg _) hL))
      (norm_nonneg _)
  obtain ⟨hMem,hBound⟩ := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hCont.aestronglyMeasurable
    hU zero_le_one (fun x => by simpa only [one_mul] using hPoint x)
  exact ⟨hMem,by simpa only [one_mul] using hBound⟩

end ChaplyginBlowup.Acoustic
