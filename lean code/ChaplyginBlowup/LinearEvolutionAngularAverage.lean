import ChaplyginBlowup.LinearEvolutionPrescribedDataUniqueness
import ChaplyginBlowup.ProfileAngularPrimitive

/-! Averaging the actual angle family preserves the trace equation and
the prescribed history or initial datum. -/

noncomputable section

open Set ContinuousLinearMap
namespace EulerLinearDuhamel.Evolution

open ChaplyginBlowup.Angle ChaplyginBlowup.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {hT : 0 ≤ T} {B : Trace T (E →L[ℝ] E)}

private theorem map_averageOf {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (P : ℝ) (L : F →L[ℝ] G) {u : ℝ → F} (hu : Continuous u) :
    L (averageOf P u) = averageOf P (fun θ => L (u θ)) := by
  unfold averageOf
  rw [L.intervalIntegral_comp_comm (hu.intervalIntegrable _ _),map_smul]

set_option maxHeartbeats 7800000 in
theorem forcedTrace_average_prescribedData (U : Evolution T hT B) (s : Icc (0:ℝ) T) (P : ℝ)
    (f W : ℝ → Trace T E) (a : ℝ → E) (hf : Continuous f) (hW : Continuous W)
    (hMean : 0 < (s:ℝ) → ∀ θ, totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 (W θ))) = (s:ℝ) • a θ)
    (hInit : (s:ℝ) = 0 → ∀ θ, W θ s = a θ)
    (hRate : ∀ θ (t : Icc (0:ℝ) T),
      HasDerivWithinAt (traceExtension hT (W θ)) (B t (W θ t)+f θ t) (Icc 0 T) (t:ℝ)) :
    let Wavg := averageOf P W
    (0 < (s:ℝ) → totalTimeIntegral s.property.1
      (traceToLp s.property.1 (restrictTrace s.property.2 Wavg)) = (s:ℝ) • averageOf P a) ∧
    ((s:ℝ) = 0 → Wavg s = averageOf P a) ∧
    ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT Wavg)
      (B t (Wavg t)+(averageOf P f) t) (Icc 0 T) (t:ℝ) := by
  intro Wavg
  let L := (totalTimeIntegral (E := E) s.property.1).comp
    ((traceToLp s.property.1).comp (restrictTrace s.property.2))
  let e := ContinuousMap.evalCLM ℝ (M := E) s
  obtain ⟨M,hM⟩ := U.exists_anchoredForcingTraceMap s
  let data (θ : ℝ) : E × Trace T E := (W θ s,f θ)
  have hData : Continuous data := (e.continuous.comp hW).prodMk hf
  have hSol (θ : ℝ) : W θ = M (data θ) :=
    U.forcedTrace_eq_of_value (f θ) (W θ) (M (data θ)) s (hM _ _).1.symm (hRate θ) (hM _ _).2
  have hFirst : (averageOf P data).1 = Wavg s :=
    (map_averageOf P (ContinuousLinearMap.fst ℝ E (Trace T E)) hData).trans
      (map_averageOf P e hW).symm
  have hSecond : (averageOf P data).2 = averageOf P f :=
    map_averageOf P (ContinuousLinearMap.snd ℝ E (Trace T E)) hData
  have hPair : averageOf P data = (Wavg s,averageOf P f) := Prod.ext hFirst hSecond
  have hWSol : Wavg = M (Wavg s,averageOf P f) := by
    rw [← hPair, map_averageOf P M hData]
    exact congrArg (averageOf P) (funext hSol)
  refine ⟨?_,?_,?_⟩
  · intro hs
    change L Wavg = (s:ℝ) • averageOf P a
    rw [map_averageOf P L hW]
    simp only [L,ContinuousLinearMap.comp_apply,hMean hs,averageOf,intervalIntegral.integral_smul,
      smul_comm (P⁻¹) (s:ℝ)]
  · intro hs
    change e Wavg = averageOf P a
    rw [map_averageOf P e hW]
    exact congrArg (averageOf P) (funext (hInit hs))
  · intro t
    have hr := (hM (Wavg s) (averageOf P f)).2 t
    rw [← hWSol] at hr
    exact hr

end EulerLinearDuhamel.Evolution
