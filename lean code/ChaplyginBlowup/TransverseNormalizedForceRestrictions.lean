import ChaplyginBlowup.TransverseHistoryTimeForceNorms
import ChaplyginBlowup.TimeTraceRestriction

/-! On the history the normalization is one, so the restricted full
normalized force has the same history time norm in both label measures. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Ray

open TimeSobolev

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace V] {ν : Measure V} [SFinite ν]

theorem traceExtension_restrictTrace_of_mem {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T)
    (f : Trace T E) {r : ℝ} (hr : r ∈ Icc 0 S) :
    traceExtension hS (restrictTrace hST f) r = traceExtension (hS.trans hST) f r := by
  unfold traceExtension
  rw [projIcc_of_mem hS hr, projIcc_of_mem (hS.trans hST) (Icc_subset_Icc_right hST hr)]
  rfl

omit [SFinite ν] in
theorem ae_restricted_normalizedForce_eq {T : ℝ} (s : Icc (0:ℝ) T) (q : Trace T ℝ)
    (hq : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1) (f : V → Trace T E) :
    (fun z : ℝ × V => traceExtension s.property.1 (restrictTrace s.property.2 (f z.2)) z.1) =ᵐ[
      (timeMeasure (s:ℝ)).prod ν] (fun z =>
        (traceExtension (s.property.1.trans s.property.2) q z.1)⁻¹ •
          traceExtension (s.property.1.trans s.property.2) (f z.2) z.1) := by
  have hTime : ∀ᵐ r ∂timeMeasure (s:ℝ), r ∈ Ioc 0 (s:ℝ) := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hTime] with z hz
  change _ = (q (projIcc 0 T (s.property.1.trans s.property.2) z.1))⁻¹ • _
  have hr : z.1 ∈ Icc 0 (s:ℝ) := Ioc_subset_Icc_self hz
  have hrT := Icc_subset_Icc_right s.property.2 hr
  rw [traceExtension_restrictTrace_of_mem s.property.1 s.property.2 (f z.2) hr,
    projIcc_of_mem _ hrT, hq ⟨z.1,hrT⟩ hr.2, inv_one, one_smul]

set_option maxHeartbeats 4800000 in
theorem memLp_restricted_timeForceNorm_l2 [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    [IsSeparable ν] {T M : ℝ} (s : Icc (0:ℝ) T) (hM : 0 ≤ M) (q : Trace T ℝ)
    (hq : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1) (f : V → Trace T E) :
    let hT := s.property.1.trans s.property.2
    let G (z : ℝ × V) := (traceExtension hT q z.1)⁻¹ • traceExtension hT (f z.2) z.1
    MemLp G 2 ((volume.restrict (Icc (0:ℝ) T)).prod ν) →
    (∀ r : ℝ, lpNorm (fun y => G (r,y)) 2 ν ≤ M) →
    MemLp (fun y => ‖traceToLp s.property.1 (restrictTrace s.property.2 (f y))‖) 2 ν ∧
      lpNorm (fun y => ‖traceToLp s.property.1 (restrictTrace s.property.2 (f y))‖) 2 ν ≤ Real.sqrt s*M := by
  intro hT G hG hBound
  let f₀ (y : V) := restrictTrace s.property.2 (f y)
  have hμ : timeMeasure (s:ℝ) ≤ volume.restrict (Icc (0:ℝ) T) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.property.2)) le_rfl
  have hF := (memLp_congr_ae (ae_restricted_normalizedForce_eq (ν := ν) s q hq f)).mpr
    (hG.mono_measure (Measure.prod_mono hμ le_rfl))
  apply memLp_historical_timeForceNorm_l2 s.property.1 hM f₀ hF
  have hTime : ∀ᵐ r ∂timeMeasure (s:ℝ), r ∈ Ioc 0 (s:ℝ) := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hTime] with r hr
  have hr₀ : r ∈ Icc 0 (s:ℝ) := Ioc_subset_Icc_self hr
  have hrT := Icc_subset_Icc_right s.property.2 hr₀
  have he : (fun y => traceExtension s.property.1 (f₀ y) r) = fun y => G (r,y) := by
    funext y
    change traceExtension s.property.1 (restrictTrace s.property.2 (f y)) r =
      (q (projIcc 0 T hT r))⁻¹ • traceExtension hT (f y) r
    rw [traceExtension_restrictTrace_of_mem s.property.1 s.property.2 (f y) hr₀,
      projIcc_of_mem _ hrT, hq ⟨r,hrT⟩ hr₀.2, inv_one, one_smul]
  rw [he]
  exact hBound r

theorem memLp_restricted_timeForceNorm_essSup {T M : ℝ} (s : Icc (0:ℝ) T) (hM : 0 ≤ M)
    (q : Trace T ℝ) (hq : ∀ t : Icc (0:ℝ) T, t ≤ s → q t = 1) (f : V → Trace T E) :
    let hT := s.property.1.trans s.property.2
    let G (z : ℝ × V) := (traceExtension hT q z.1)⁻¹ • traceExtension hT (f z.2) z.1
    let F (y : V) := ‖traceToLp s.property.1 (restrictTrace s.property.2 (f y))‖
    AEStronglyMeasurable F ν →
    (∀ᵐ z ∂((volume.restrict (Icc (0:ℝ) T)).prod ν), ‖G z‖ ≤ M) →
    MemLp F ∞ ν ∧ lpNorm F ∞ ν ≤ Real.sqrt s*M := by
  intro hT G F hMeas hG
  have hμ : timeMeasure (s:ℝ) ≤ volume.restrict (Icc (0:ℝ) T) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right s.property.2)) le_rfl
  apply memLp_historical_timeForceNorm_essSup s.property.1 hM (fun y => restrictTrace s.property.2 (f y)) hMeas
  filter_upwards [ae_restricted_normalizedForce_eq (ν := ν) s q hq f,
    hG.filter_mono (ae_mono (Measure.prod_mono hμ le_rfl))] with z hz hBound
  rw [hz]
  exact hBound

end ChaplyginBlowup.Ray
