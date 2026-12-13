import ChaplyginBlowup.SpatialMollifierAnnularLimit

/-! Pure spatial convolution on the original time slab, including fields
given by jointly almost-everywhere measurable representatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Dyadic

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem spatiallyMollify_congr_ae {τ : Measure ℝ} [SFinite τ] (n : ℕ) {F G : SpaceTime → E}
    (h : F =ᵐ[τ.prod (volume : Measure Space)] G) :
    spatiallyMollify n F =ᵐ[τ.prod (volume : Measure Space)] spatiallyMollify n G := by
  have hSlices := Measure.ae_ae_eq_curry_of_prod h
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ) (ν := (volume : Measure Space))).ae hSlices]
    with z hz
  change (∫ y, spatialSmoothingKernel n (z.2-y) • F (z.1,y)) =
    ∫ y, spatialSmoothingKernel n (z.2-y) • G (z.1,y)
  exact integral_congr_ae (hz.mono fun y hy => congrArg (spatialSmoothingKernel n (z.2-y) • ·) hy)

omit [CompleteSpace E] in
theorem aestronglyMeasurable_spatiallyMollify {τ : Measure ℝ} [SFinite τ] (n : ℕ)
    {F : SpaceTime → E} (hF : AEStronglyMeasurable F (τ.prod volume)) :
    AEStronglyMeasurable (spatiallyMollify n F) (τ.prod volume) :=
  (stronglyMeasurable_spatiallyMollify n hF.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (spatiallyMollify_congr_ae n hF.ae_eq_mk).symm

omit [CompleteSpace E] in
theorem spatiallyMollify_time_indicator (n : ℕ) (I : Set ℝ) (F : SpaceTime → E) :
    spatiallyMollify n ((Prod.fst ⁻¹' I).indicator F) =
      (Prod.fst ⁻¹' I).indicator (spatiallyMollify n F) := by
  funext z
  by_cases hz : z.1 ∈ I
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' I from hz)]
    change (∫ y, spatialSmoothingKernel n (z.2-y) • (Prod.fst ⁻¹' I).indicator F (z.1,y)) =
      ∫ y, spatialSmoothingKernel n (z.2-y) • F (z.1,y)
    apply integral_congr_ae
    exact Eventually.of_forall fun y => congrArg (spatialSmoothingKernel n (z.2-y) • ·)
      (indicator_of_mem (show (z.1,y) ∈ Prod.fst ⁻¹' I from hz) F)
  · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' I from hz)]
    change (∫ y, spatialSmoothingKernel n (z.2-y) • (Prod.fst ⁻¹' I).indicator F (z.1,y)) = 0
    have he : (fun y => spatialSmoothingKernel n (z.2-y) • (Prod.fst ⁻¹' I).indicator F (z.1,y)) = 0 := by
      funext y
      rw [indicator_of_notMem (show (z.1,y) ∉ Prod.fst ⁻¹' I from hz),smul_zero,Pi.zero_apply]
    rw [he]
    exact integral_zero Space E

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem sourceNorm_ae_eq (τ : Measure ℝ) {F G : SpaceTime → E}
    (h : F =ᵐ[τ.prod (volume : Measure Space)] G) : sourceNorm τ F = sourceNorm τ G := by
  apply tsum_congr
  intro j
  rw [shellL2,shellL2,eLpNorm_congr_ae (ae_restrict_of_ae h)]

/-- Uniform bound and strong convergence on the same time window, with no
regularity in time required of the source. -/
theorem spatiallyMollify_restrict_sourceNorm {I : Set ℝ} (hI : MeasurableSet I)
    {F : SpaceTime → E} (hF : AEStronglyMeasurable F (((volume : Measure ℝ).restrict I).prod volume))
    (hSource : sourceNorm ((volume : Measure ℝ).restrict I) F ≠ ⊤) :
    let τ := (volume : Measure ℝ).restrict I
    (∀ n, sourceNorm τ (spatiallyMollify n F) ≤ spatialSmoothingSourceConstant * sourceNorm τ F) ∧
    Tendsto (fun n => sourceNorm τ (spatiallyMollify n F-F)) atTop (𝓝 0) := by
  intro τ
  let G := hF.mk F
  let S : Set SpaceTime := Prod.fst ⁻¹' I
  let H := S.indicator G
  have hG : StronglyMeasurable G := hF.stronglyMeasurable_mk
  have hE : F =ᵐ[τ.prod volume] G := hF.ae_eq_mk
  have hH : StronglyMeasurable H := hG.indicator (hI.preimage measurable_fst)
  have hGH : sourceNorm volume H = sourceNorm τ G := sourceNorm_time_indicator I hI G
  have hSourceG : sourceNorm volume H ≠ ⊤ := by
    rwa [hGH,← sourceNorm_ae_eq τ hE]
  have hM (n : ℕ) : spatiallyMollify n F =ᵐ[τ.prod volume] spatiallyMollify n G :=
    spatiallyMollify_congr_ae n hE
  have hDiff (n : ℕ) : (spatiallyMollify n F-F) =ᵐ[τ.prod volume] (spatiallyMollify n G-G) :=
    (hM n).sub hE
  have hT (n : ℕ) : spatiallyMollify n H = S.indicator (spatiallyMollify n G) :=
    spatiallyMollify_time_indicator n I G
  constructor
  · intro n
    have h := spatiallyMollify_sourceNorm_le n hH hSourceG
    rw [hT,sourceNorm_time_indicator I hI,hGH,← sourceNorm_ae_eq τ hE,← sourceNorm_ae_eq τ (hM n)] at h
    exact h
  · have h := spatiallyMollify_sourceNorm_zero hH hSourceG
    have he (n : ℕ) : spatiallyMollify n H-H = S.indicator (spatiallyMollify n G-G) := by
      rw [hT]
      funext z
      by_cases hz : z ∈ S <;> simp [H,hz]
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change sourceNorm volume (spatiallyMollify n H-H) = sourceNorm τ (spatiallyMollify n F-F)
    rw [he,sourceNorm_time_indicator I hI,sourceNorm_ae_eq τ (hDiff n)]

end ChaplyginBlowup.Dyadic
