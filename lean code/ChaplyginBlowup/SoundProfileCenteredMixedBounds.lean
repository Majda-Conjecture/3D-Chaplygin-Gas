import ChaplyginBlowup.SoundProfileMeanCylinderReadout

/-! The centered nonlinear term of the actual transverse force is
estimated on the same angle cylinder, at the same mixed order. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray Angle

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12500000 in
theorem profile_centered_mixedArray_bounds {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {μ : Measure Space} [SFinite μ] (F : ℝ × (Space × ℝ) → AcousticFibre)
    (hF : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set (Space × ℝ))))
    (j m : ℕ) (t : Icc (0:ℝ) T) :
    let ν : Measure ℝ := (ENNReal.ofReal p)⁻¹ • volume.restrict (Ioc 0 p)
    let mean (z : SpaceTime) := averageOf p (fun θ => F (z.1,(z.2,θ)))
    let J (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) z m
    let Jc (z : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T
      (fun w : ℝ × (Space × ℝ) => F w - mean (w.1,w.2.1)) j t) z m
    (∀ B : Space → ℝ, (∀ x θ, θ ∈ Icc 0 p → ‖J (x,θ)‖ ≤ B x) →
      ∀ x θ, θ ∈ Icc 0 p → ‖Jc (x,θ)‖ ≤ 2*B x) ∧
    (MemLp J 2 (μ.prod ν) → MemLp Jc 2 (μ.prod ν) ∧ lpNorm Jc 2 (μ.prod ν) ≤ 2*lpNorm J 2 (μ.prod ν)) := by
  intro ν mean J Jc
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let V := profileSlabTimeSlice T F j t
  let B := profileSlabTimeSlice T mean j t
  let W (x : Space × ℝ) := orderedWordJet transverseLabelAngleAxis (fun y => B y.1) x m
  let K (x : Space) := orderedWordJet axis B x m
  let P (x : Space × ℝ) := orderedWordJet profileSpatialAngleAxis V x m
  have hV := profileSlabTimeSlice_contDiff hT hF j t
  have hMean : ContDiffOn ℝ ∞ mean S := by
    let g (w : SpaceTime × ℝ) := F (w.1.1,(w.1.2,w.2))
    have hSwap : ContDiff ℝ ∞ (fun w : SpaceTime × ℝ => (w.1.1,(w.1.2,w.2))) :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    have hg : ContDiffOn ℝ ∞ g (S ×ˢ univ) := hF.comp hSwap.contDiffOn (fun _ hw => ⟨hw.1.1,mem_univ _⟩)
    exact (intervalIntegral_contDiffOn_product (isClosed_Icc.prod isClosed_univ)
      ((convex_Icc _ _).prod convex_univ) ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hp.le hg).const_smul p⁻¹
  have hB := profileSlabTimeSlice_contDiff hT hMean j t
  have hBLift : ContDiff ℝ ∞ (fun z : Space × ℝ => B z.1) := hB.comp contDiff_fst
  have hPCont : Continuous P := by
    simpa only [one_smul] using continuous_orderedWordJet_smul profileSpatialAngleAxis 1 hV m
  have hKCont : Continuous K := by
    simpa only [one_smul] using continuous_orderedWordJet_smul axis 1 hB m
  have hWCont : Continuous W := by
    simpa only [one_smul] using continuous_orderedWordJet_smul transverseLabelAngleAxis 1 hBLift m
  have hMeanJet (x : Space) : K x = averageOf p (fun θ => P (x,θ)) := by
    change orderedWordJet axis B x m = _
    rw [show B = fun x => averageOf p (fun θ => V (x,θ)) from
      funext (profileSlabTimeSlice_angularAverage_eq hT hp.le F hF j t)]
    exact orderedWordJet_angularAverage_eq hp.le V hV m x
  have hSpace (z : Space × ℝ) : ‖P z‖ ≤ ‖J z‖ := norm_profileSpatialAngleWordJet_le V z m
  have hLift (z : Space × ℝ) : ‖W z‖ = ‖K z.1‖ := norm_profileWordJet_eq_of_constantAngle hB z m
  have hSlice : profileSlabTimeSlice T (fun w : ℝ × (Space × ℝ) => F w - mean (w.1,w.2.1)) j t =
      fun x => V x-B x.1 := by
    funext x
    have hMapF : MapsTo (fun s : ℝ => (s,x)) I (I ×ˢ (univ : Set (Space × ℝ))) :=
      fun _ hs => ⟨hs,mem_univ _⟩
    have hMapM : MapsTo (fun s : ℝ => (s,x.1)) I S := fun _ hs => ⟨hs,mem_univ _⟩
    have hpath (y : Space × ℝ) : ContDiff ℝ ∞ (fun s : ℝ => (s,y)) := contDiff_id.prodMk contDiff_const
    have hpathM : ContDiff ℝ ∞ (fun s : ℝ => (s,x.1)) := contDiff_id.prodMk contDiff_const
    have h₁ := (hF.comp (hpath x).contDiffOn hMapF) t t.property
    have h₂ := (hMean.comp hpathM.contDiffOn hMapM) t t.property
    exact iteratedDerivWithin_sub t.property (uniqueDiffOn_Icc hT)
      (h₁.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
      (h₂.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))
  have hCentered : Jc = J-W := by
    funext z
    dsimp only [Jc]
    rw [hSlice]
    apply PiLp.ext
    intro word
    exact orderedDerivative_sub isOpen_univ _ hV.contDiffOn hBLift.contDiffOn (mem_univ z)
  constructor
  · intro H hH x θ hθ
    have hK : ‖K x‖ ≤ H x := by
      rw [hMeanJet]
      exact norm_averageOf_le_of_interval_bound hp _ (fun s hs => (hSpace (x,s)).trans (hH x s hs))
    rw [hCentered]
    calc
      ‖J (x,θ)-W (x,θ)‖ ≤ ‖J (x,θ)‖+‖W (x,θ)‖ := norm_sub_le _ _
      _ ≤ 2*H x := by rw [hLift,two_mul]; exact add_le_add (hH x θ hθ) hK
  · intro hJ
    let : IsProbabilityMeasure ν := by
      constructor
      change (ENNReal.ofReal p)⁻¹ * (volume.restrict (Ioc 0 p)) univ = 1
      rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
    have hPm : MemLp P 2 (μ.prod ν) :=
      hJ.norm.mono' hPCont.aestronglyMeasurable (Filter.Eventually.of_forall hSpace)
    have hPB : lpNorm P 2 (μ.prod ν) ≤ lpNorm J 2 (μ.prod ν) := by
      have h := lpNorm_mono_real hJ.norm hSpace
      rwa [lpNorm_norm hJ.aestronglyMeasurable] at h
    have hK : MemLp K 2 μ ∧ lpNorm K 2 μ ≤ lpNorm P 2 (μ.prod ν) := by
      rw [show K = fun x => averageOf p (fun θ => P (x,θ)) from funext hMeanJet]
      exact memLp_and_lpNorm_averageOf_two_le hp P hPm
    have hKF : MemLp (K ∘ Prod.fst) 2 (μ.prod ν) := hK.1.comp_fst ν
    have hWm : MemLp W 2 (μ.prod ν) := hKF.norm.mono' hWCont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (hLift z).le)
    have hWL : lpNorm W 2 (μ.prod ν) = lpNorm K 2 μ := by
      have hMap : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
      have hEq : eLpNorm W 2 (μ.prod ν) = eLpNorm K 2 μ :=
        (eLpNorm_congr_norm_ae (Filter.Eventually.of_forall hLift)).trans
          (eLpNorm_comp_measurePreserving hKCont.aestronglyMeasurable hMap)
      rw [← toReal_eLpNorm hWm.aestronglyMeasurable,← toReal_eLpNorm hK.1.aestronglyMeasurable,hEq]
    rw [hCentered]
    refine ⟨hJ.sub hWm, (lpNorm_sub_le hJ (by norm_num)).trans ?_⟩
    rw [hWL,two_mul]
    exact add_le_add le_rfl (hK.2.trans hPB)

end ChaplyginBlowup.Acoustic
