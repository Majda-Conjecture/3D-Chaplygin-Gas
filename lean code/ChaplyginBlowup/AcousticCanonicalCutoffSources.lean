import ChaplyginBlowup.AcousticSobolevSpatialCutoff
import ChaplyginBlowup.AcousticWeakCutoffBound
import ChaplyginBlowup.AcousticClosedSlabFluxCoefficient
import ChaplyginBlowup.AcousticSourceContinuity
import ChaplyginBlowup.AcousticCompactWorkFactors

/-! The actual potential cutoff correction has the canonical weak
product gradient, with source components kept in their original spaces. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 3000000 in
/-- The ordinary cutoff source retains its actual scalar component,
canonical potential, and physical product gradient. The extra potential
term is the true cutoff coefficient times the same homogeneous solution. -/
theorem canonical_actual_ordinary_cutoff_source {T : ℝ} (hT : 0 < T)
    {U F : Variables ℝ} (hU : U.Sobolev (timeMeasure T)) (hF : F.Sobolev (timeMeasure T))
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hvₓ : ∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => v (t,x)))
    {R : ℝ} (hR : 0 < R)
    (hG : AEStronglyMeasurable (cutPressureSourceOfWeakGradient (outerCutoff R) c U F.p v)
      ((timeMeasure T).prod volume)) :
    let χ := outerCutoff R
    (⟨cutPressureSourceOfWeakGradient χ c U F.p v,
      fun z => (F.spatialCut R).q z+weakPotentialCutGradient χ U v z,
      cutPotentialSource χ U.potential F.potential v⟩ : Variables ℝ).Sobolev (timeMeasure T) := by
  intro χ
  let τ := timeMeasure T
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let β (z : SpaceTime) := ⟪v z,gradient χ z.2⟫
  let D (z : SpaceTime) := gradient (fun y => β (z.1,y)) z.2
  let G := cutPressureSourceOfWeakGradient χ c U F.p v
  let P (z : SpaceTime) := G z-(F.spatialCut R).p z
  let Z : Variables ℝ :=
    ⟨P,fun z => β z • U.q z+U.potential z • D z,fun z => β z*U.potential z⟩
  have hχ := outerCutoff_smooth R
  have hχK := outerCutoff_compact hR
  have hβ : ContDiffOn ℝ 1 β S := hv.inner ℝ
    (((smooth_gradient hχ).of_le (by simp)).comp contDiff_snd).contDiffOn
  have hβM : AEStronglyMeasurable β (τ.prod volume) :=
    aestronglyMeasurable_timeMeasure_prod_of_continuousOn hβ.continuousOn
  have hDc : ContinuousOn D S :=
    (InnerProductSpace.toDual ℝ Space).symm.continuous.comp_continuousOn
      (closedSlab_spatialDerivative_continuousOn hT hβ).2
  have hDM : AEStronglyMeasurable D (τ.prod volume) := by
    have hμ : (volume : Measure SpaceTime).restrict (Ioc 0 T ×ˢ (univ : Set Space)) = τ.prod volume := by
      change ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Ioc 0 T ×ˢ univ) = _
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [← hμ]
    exact (hDc.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hβSpace : ∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => β (t,x)) ∧ HasCompactSupport (fun x => β (t,x)) := by
    filter_upwards [hvₓ] with t ht
    refine ⟨ht.inner ℝ (smooth_gradient hχ),?_⟩
    apply hχK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra h
    have hg : gradient χ x = 0 := by rw [gradient,fderiv_of_notMem_tsupport ℝ h,map_zero]
    exact hx (by change ⟪v (t,x),gradient χ x⟫ = 0; rw [hg,inner_zero_right])
  have hCut := hF.spatialCut_preserves hR
  have hZ : Z.Sobolev τ := hU.mul_compactSpatialCoefficient (hG.sub hCut.p_meas) hβM hDM hβSpace
  have hSum := hCut.add hZ
  have he : F.spatialCut R + Z = ⟨G,fun z => (F.spatialCut R).q z+weakPotentialCutGradient χ U v z,
      cutPotentialSource χ U.potential F.potential v⟩ := by
    change (⟨fun z => (F.spatialCut R).p z+P z,
      fun z => (F.spatialCut R).q z+weakPotentialCutGradient χ U v z,
      fun z => (F.spatialCut R).potential z+β z*U.potential z⟩ : Variables ℝ) = _
    congr 1
    · funext z
      change (F.spatialCut R).p z+(G z-(F.spatialCut R).p z) = G z
      ring
    · funext z
      change χ z.2*F.potential z + β z*U.potential z = χ z.2*F.potential z + U.potential z*β z
      ring
  rwa [he] at hSum

end ChaplyginBlowup.Acoustic
