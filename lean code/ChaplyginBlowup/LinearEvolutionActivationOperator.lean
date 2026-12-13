import ChaplyginBlowup.LinearEvolutionAtActivation
import ChaplyginBlowup.TimeTraceBilinearApplication
import ChaplyginBlowup.TimePrimitiveGraph
import ChaplyginBlowup.ProfileAngularPrimitive

/-! The activated solution depends boundedly and linearly on the force
when its activation value is read by a bounded linear operator. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.TimeSobolev ChaplyginBlowup.Angle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {T : ℝ} {hT : 0 ≤ T} {B : Trace T (E →L[ℝ] E)}

set_option maxHeartbeats 11000000 in
theorem exists_activatedSolution_continuousLinear
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (U : Evolution T hT B) (s : Icc (0:ℝ) T)
    (forcing : F →L[ℝ] Trace T E) (initial : F →L[ℝ] E) :
    ∃ L : F →L[ℝ] Trace T E,
      (∀ f : F, L f s = initial f ∧
        (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (L f))
          (B t (L f t)+forcing f t) (Icc 0 T) t) ∧
        ∀ t : Icc (0:ℝ) T, L f t = U.propagator t s (initial f)+
          ∫ r in (s:ℝ)..(t:ℝ), U.forward t (U.transformedForcing (forcing f) r)) ∧
      ∀ (period : ℝ) (f : ℝ → F), Continuous f → averageOf period f = 0 →
        averageOf period (fun θ => L (f θ)) = 0 := by
  let Q : F →L[ℝ] Trace T E := (traceClmApply T U.backward).comp forcing
  let P : F →L[ℝ] Trace T E := (primitiveTrace hT).comp ((traceToLp hT).comp Q)
  let B₀ : E →L[ℝ] Trace T E := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)
  let ev : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ s
  let L : F →L[ℝ] Trace T E := (traceClmApply T U.forward).comp
    (B₀.comp ((U.backward s).comp initial-ev.comp P)+P)
  have hP (f : F) (t : Icc (0:ℝ) T) :
      P f t = ∫ r in (0:ℝ)..(t:ℝ), U.transformedForcing (forcing f) r := by
    change primitiveTrace hT (traceToLp hT (Q f)) t = _
    rw [primitiveTrace_apply]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le t.property.1]
    have hμ : (volume : Measure ℝ).restrict (Ioc 0 (t:ℝ)) ≤ timeMeasure T :=
      Measure.restrict_mono (Ioc_subset_Ioc_right t.property.2) le_rfl
    exact (traceToLp_ae hT (Q f)).filter_mono (ae_mono hμ)
  have hFormula (f : F) (t : Icc (0:ℝ) T) :
      L f t = U.propagator t s (initial f)+
        ∫ r in (s:ℝ)..(t:ℝ), U.forward t (U.transformedForcing (forcing f) r) := by
    have hG := U.transformedForcing_continuous (forcing f)
    have hI := intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable (μ := volume) (0:ℝ) (s:ℝ))
      (hG.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
    change U.forward t (U.backward s (initial f)-P f s+P f t) = _
    rw [hP f s,hP f t,← hI]
    rw [show U.backward s (initial f)-(∫ r in (0:ℝ)..(s:ℝ), U.transformedForcing (forcing f) r)+
       ((∫ r in (0:ℝ)..(s:ℝ), U.transformedForcing (forcing f) r)+
        ∫ r in (s:ℝ)..(t:ℝ), U.transformedForcing (forcing f) r) =
       U.backward s (initial f)+∫ r in (s:ℝ)..(t:ℝ), U.transformedForcing (forcing f) r by abel]
    simp only [map_add,propagator,comp_apply,
      (U.forward t).intervalIntegral_comp_comm (hG.intervalIntegrable (s:ℝ) (t:ℝ))]
  refine ⟨L,?_,?_⟩
  · intro f
    obtain ⟨W,hWs,hWd,hW⟩ := U.exists_solution_with_value_at (forcing f) s (initial f)
    have hLW : L f = W := ContinuousMap.ext fun t => (hFormula f t).trans (hW t).symm
    rw [hLW]
    exact ⟨hWs,hWd,hW⟩
  · intro period f hf hAvg
    unfold averageOf at hAvg ⊢
    rw [L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 period),← map_smul,hAvg,map_zero]

end EulerLinearDuhamel.Evolution
