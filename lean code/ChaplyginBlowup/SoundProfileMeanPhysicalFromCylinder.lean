import ChaplyginBlowup.SoundProfileMeanCylinderReadout

/-! Recover the actual spatial weighted array of an angle-independent
mean from the finite prefix's cylinder record. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 13500000 in
theorem profileMean_physicalTimeArray_of_cylinder {T a R : ℝ} (hT : 0 < T)
    (M : SpaceTime → SoundState) (hM : ContDiffOn ℝ ∞ M (Icc 0 T ×ˢ (univ : Set Space)))
    (j m : ℕ) (t : Icc (0:ℝ) T) :
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let f := fun x => soundFibreEquiv (profileSlabTimeSlice T M j t x)
    let K := fun x => orderedWordJet axis f x m
    let J := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre (M ∘ Prod.fst)) j t m
    MemLp J 2 (profileCylinderMeasure a R) →
    MemLp K 2 μ ∧ lpNorm K 2 μ = (Real.sqrt (2*Real.pi))⁻¹*lpNorm J 2 (profileCylinderMeasure a R) := by
  intro χ μ f K J hJ
  let ν := (volume : Measure ℝ).restrict (Ico 0 (2*Real.pi))
  have hχ := conjugatingWeight_contDiff a R
  have hμ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal ((hχ.pow 2).continuous)
  have hμs : SigmaFinite μ := sigmaFinite_of_locallyFinite
  have hν : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ico 0 (2*Real.pi))))
  have hNorm (z : Space × ℝ) : ‖J z‖ = ‖K z.1‖ := by
    have h := (profileMean_cylinderTimeArray_bounds (a := a) (R := R) hT M hM j m t).1 z
    change ‖(1:ℝ) • orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (fun q : ℝ × (Space × ℝ) => soundFibreEquiv (M (q.1,q.2.1))) j t) z m‖ = ‖K z.1‖
    rw [one_smul]
    exact h
  have hf : ContDiff ℝ ∞ f := soundFibreEquiv.contDiff.comp (profileSlabTimeSlice_contDiff hT hM j t)
  have hK : Continuous K := by
    simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hf m
  have hMass : ν univ = ENNReal.ofReal (2*Real.pi) := by
    rw [show ν = volume.restrict (Ico 0 (2*Real.pi)) from rfl,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero]
  have hπ : 0 < 2*Real.pi := by positivity
  have hFactor : 0 < ENNReal.ofReal (2*Real.pi) ^ (1/2:ℝ) :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hπ) ENNReal.ofReal_ne_top
  have hEq : eLpNorm J 2 (profileCylinderMeasure a R) =
      (ENNReal.ofReal (2*Real.pi))^(1/2:ℝ)*eLpNorm K 2 μ := by
    change eLpNorm J 2 (μ.prod ν) = _
    calc
      _ = eLpNorm (K ∘ Prod.fst) 2 (μ.prod ν) := eLpNorm_congr_norm_ae (Eventually.of_forall hNorm)
      _ = eLpNorm K 2 ((μ.prod ν).map Prod.fst) :=
        (eLpNorm_map_measure hK.aestronglyMeasurable measurable_fst.aemeasurable).symm
      _ = _ := by
        rw [Measure.map_fst_prod,hMass,eLpNorm_smul_measure_of_ne_top (by norm_num)]
        congr 1
        norm_num
  have hMem : MemLp K 2 μ := by
    refine ⟨hK.aestronglyMeasurable,lt_top_iff_ne_top.mpr ?_⟩
    intro hTop
    have hBad := hJ.eLpNorm_ne_top
    rw [hEq,hTop,ENNReal.mul_top hFactor.ne'] at hBad
    exact hBad rfl
  refine ⟨hMem,?_⟩
  rw [← toReal_eLpNorm hJ.aestronglyMeasurable,hEq,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hπ.le,← Real.sqrt_eq_rpow,toReal_eLpNorm hMem.aestronglyMeasurable]
  rw [← mul_assoc,inv_mul_cancel₀ (Real.sqrt_pos.mpr hπ).ne',one_mul]

end ChaplyginBlowup.Acoustic
