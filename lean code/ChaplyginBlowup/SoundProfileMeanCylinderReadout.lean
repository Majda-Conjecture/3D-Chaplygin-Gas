import ChaplyginBlowup.SoundProfileMeanPhysicalAveraging
import ChaplyginBlowup.ProfileCylinderMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! A spatially varying mean is constant along the angle. Its spatial
array is included isometrically in the spatial-angle array, and the
period contributes exactly its square-root length to the L2 norm. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

private theorem orderedDerivative_constantAngle {f : Space → AcousticFibre} (hf : ContDiff ℝ ∞ f)
    (ds : List (Space × ℝ)) :
    orderedDerivative ds (fun z => f z.1) = fun z => orderedDerivative (ds.map Prod.fst) f z.1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [orderedDerivative,List.map_cons,orderedDerivative,ih]
    funext z
    let u := orderedDerivative (ds.map Prod.fst) f
    have hu : Differentiable ℝ u :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).differentiable (by simp)
    exact congrArg (fun L : (Space × ℝ) →L[ℝ] AcousticFibre => L d)
      ((hu z.1).hasFDerivAt.comp z (fst ℝ Space ℝ).hasFDerivAt).fderiv

private theorem orderedDerivative_zeroDirection (f : Space → AcousticFibre) (ds : List Space)
    (h : 0 ∈ ds) : orderedDerivative ds f = 0 := by
  induction ds with
  | nil => simp at h
  | cons d ds ih =>
    rcases List.mem_cons.mp h with rfl | hd
    · funext x
      simp only [orderedDerivative,directional,map_zero,Pi.zero_apply]
    · rw [orderedDerivative,ih hd]
      funext x
      simp [directional]

theorem profile_angleSlot_zero_of_constantAngle {f : Space → AcousticFibre} (hf : ContDiff ℝ ∞ f)
    (z : Space × ℝ) (m : ℕ) (w : Fin m → Fin 4) (i : Fin m) (hi : w i = Fin.last 3) :
    orderedWordJet transverseLabelAngleAxis (fun y => f y.1) z m w = 0 := by
  change orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ w)) (fun y => f y.1) z = 0
  rw [orderedDerivative_constantAngle hf]
  have hzero : (0:Space) ∈ (List.ofFn (transverseLabelAngleAxis ∘ w)).map Prod.fst := by
    refine List.mem_map.mpr ⟨transverseLabelAngleAxis (w i),List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
    rw [hi]
    simp only [transverseLabelAngleAxis,Fin.lastCases_last]
  rw [orderedDerivative_zeroDirection f _ hzero]
  rfl

set_option maxHeartbeats 7300000 in
theorem norm_profileWordJet_eq_of_constantAngle {f : Space → AcousticFibre} (hf : ContDiff ℝ ∞ f)
    (z : Space × ℝ) (m : ℕ) :
    ‖orderedWordJet transverseLabelAngleAxis (fun y => f y.1) z m‖ = ‖orderedWordJet axis f z.1 m‖ := by
  classical
  let e : (Fin m → Fin 3) ↪ (Fin m → Fin 4) :=
    ⟨fun w => Fin.castSucc ∘ w,fun v w h => funext fun i => Fin.castSucc_injective 3 (congrFun h i)⟩
  let J := orderedWordJet transverseLabelAngleAxis (fun y => f y.1) z m
  let K := orderedWordJet axis f z.1 m
  have hWord (w : Fin m → Fin 3) : J (e w) = K w := by
    change orderedDerivative (List.ofFn (transverseLabelAngleAxis ∘ Fin.castSucc ∘ w)) (fun y => f y.1) z =
      orderedDerivative (List.ofFn (axis ∘ w)) f z.1
    rw [orderedDerivative_constantAngle hf,List.map_ofFn]
    have hAxis : Prod.fst ∘ transverseLabelAngleAxis ∘ Fin.castSucc ∘ w = axis ∘ w := by
      funext i
      simp only [Function.comp_apply,transverseLabelAngleAxis,Fin.lastCases_castSucc]
    rw [hAxis]
  have hOff (w : Fin m → Fin 4) (hw : w ∉ univ.map e) : J w = 0 := by
    obtain ⟨i,hi⟩ : ∃ i, w i = Fin.last 3 := by
      by_contra! h
      let u (i : Fin m) : Fin 3 := (w i).castLT (by
        have hne : (w i).val ≠ 3 := fun he => h i (Fin.ext he)
        have hi := (w i).isLt
        omega)
      apply hw
      exact Finset.mem_map.mpr ⟨u,mem_univ _,funext fun i => Fin.ext rfl⟩
    exact profile_angleSlot_zero_of_constantAngle hf z m w i hi
  change ‖J‖ = ‖K‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp_rw [← hWord]
  rw [← Finset.sum_map (f := fun w => ‖J w‖^2) (s := univ) (e := e)]
  symm
  exact sum_subset (subset_univ _) (fun w _ hw => by simp [hOff w hw])

set_option maxHeartbeats 7800000 in
theorem profileMean_cylinderTimeArray_bounds {T a R : ℝ} (hT : 0 < T)
    (M : SpaceTime → SoundState) (hM : ContDiffOn ℝ ∞ M (Icc 0 T ×ˢ (univ : Set Space)))
    (j m : ℕ) (t : Icc (0:ℝ) T) :
    let χ := conjugatingWeight a R
    let μ := densityMeasure (fun x => (χ x)^2)
    let f := fun x => soundFibreEquiv (profileSlabTimeSlice T M j t x)
    let K := fun x => orderedWordJet axis f x m
    let J := fun z => orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (fun q : ℝ × (Space × ℝ) => soundFibreEquiv (M (q.1,q.2.1))) j t) z m
    (∀ z, ‖J z‖ = ‖K z.1‖) ∧
    (MemLp K 2 μ → MemLp J 2 (profileCylinderMeasure a R) ∧
      lpNorm J 2 (profileCylinderMeasure a R) = Real.sqrt (2*Real.pi) * lpNorm K 2 μ) := by
  intro χ μ f K J
  let ν := (volume : Measure ℝ).restrict (Ico 0 (2*Real.pi))
  have hf : ContDiff ℝ ∞ f := soundFibreEquiv.contDiff.comp (profileSlabTimeSlice_contDiff hT hM j t)
  have hRead : profileSlabTimeSlice T (fun q : ℝ × (Space × ℝ) => soundFibreEquiv (M (q.1,q.2.1))) j t =
      fun z => f z.1 := by
    funext z
    exact congrFun (profileSlabTimeSlice_map hT soundFibreEquiv.toContinuousLinearMap hM j t) z.1
  have hJ : Continuous J := by
    dsimp only [J]
    rw [hRead]
    have hLift : ContDiff ℝ ∞ (fun z : Space × ℝ => f z.1) := hf.comp contDiff_fst
    simpa only [one_smul] using continuous_orderedWordJet_smul transverseLabelAngleAxis 1 hLift m
  have hK : Continuous K := by
    simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hf m
  have hNorm (z : Space × ℝ) : ‖J z‖ = ‖K z.1‖ := by
    dsimp only [J]
    rw [hRead]
    exact norm_profileWordJet_eq_of_constantAngle hf z m
  refine ⟨hNorm,fun hKm => ?_⟩
  have hμ : IsLocallyFiniteMeasure μ := IsLocallyFiniteMeasure.withDensity_ofReal
    (((conjugatingWeight_contDiff a R).pow 2).continuous)
  have hμs : SigmaFinite μ := sigmaFinite_of_locallyFinite
  have hν : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ico 0 (2*Real.pi))))
  have hProd : MemLp (fun z : Space × ℝ => K z.1) 2 (μ.prod ν) := hKm.comp_fst ν
  refine ⟨hProd.norm.mono' hJ.aestronglyMeasurable (Filter.Eventually.of_forall fun z => (hNorm z).le),?_⟩
  change lpNorm J 2 (μ.prod ν) = _
  have hMass : ν univ = ENNReal.ofReal (2*Real.pi) := by
    rw [show ν = volume.restrict (Ico 0 (2*Real.pi)) from rfl,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero]
  have hEnorm : eLpNorm J 2 (μ.prod ν) = ENNReal.ofReal (2*Real.pi) ^ (1/2:ℝ) * eLpNorm K 2 μ := by
    calc
      _ = eLpNorm (K ∘ Prod.fst) 2 (μ.prod ν) := eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hNorm)
      _ = eLpNorm K 2 ((μ.prod ν).map Prod.fst) := (eLpNorm_map_measure hK.aestronglyMeasurable measurable_fst.aemeasurable).symm
      _ = _ := by
        rw [Measure.map_fst_prod,hMass,eLpNorm_smul_measure_of_ne_top (by norm_num)]
        congr 1
        norm_num
  rw [← toReal_eLpNorm hJ.aestronglyMeasurable,hEnorm,ENNReal.toReal_mul,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity),← Real.sqrt_eq_rpow,toReal_eLpNorm hKm.aestronglyMeasurable]

end ChaplyginBlowup.Acoustic
