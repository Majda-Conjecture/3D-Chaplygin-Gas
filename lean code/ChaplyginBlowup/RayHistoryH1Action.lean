import ChaplyginBlowup.Equation
import ChaplyginBlowup.AcousticTimeTestGraph
import ChaplyginBlowup.TimeInnerParts

/-! The history boundary identity on the full time H¹ test space.
The continuous classical path is paired with the actual weak derivative
and trace of the test, rather than with an independently supplied velocity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open TimeSobolev

/-- A classical normal Jacobi equation has the expected boundary form against
every transverse H¹ variation with zero left trace. No classical derivative
of the variation is assumed. -/
theorem history_endpoint_eq_H1_action {T : ℝ} (hT : 0 < T)
    {H : ℝ → Space →L[ℝ] Space} (hH : ContinuousOn H (Icc 0 T))
    {ξ dξ ddξ m : ℝ → Space} {normalForce : ℝ → ℝ}
    (hξ : ∀ t ∈ Icc 0 T, HasDerivAt ξ (dξ t) t)
    (hdξ : ∀ t ∈ Icc 0 T, HasDerivAt dξ (ddξ t) t)
    (hcddξ : ContinuousOn ddξ (Icc 0 T))
    (hODE : ∀ t ∈ Icc 0 T, ddξ t + H t (ξ t) = normalForce t • m t)
    (η : H1 (E := Space) T)
    (hη₀ : trace hT η (leftEndpoint hT.le) = 0)
    (hTangent : ∀ t : Icc (0 : ℝ) T, ⟪m t, trace hT η t⟫ = 0) :
    let hcξ : ContinuousOn ξ (Icc 0 T) :=
      fun t ht => (hξ t ht).continuousAt.continuousWithinAt
    let hcdξ : ContinuousOn dξ (Icc 0 T) :=
      fun t ht => (hdξ t ht).continuousAt.continuousWithinAt
    ⟪dξ T, trace hT η (rightEndpoint hT.le)⟫ =
      ⟪continuousTimeL2 hcdξ, (η : Graph T Space).snd⟫ -
        ⟪continuousTimeL2 (hH.clm_apply hcξ), (η : Graph T Space).fst⟫ := by
  intro hcξ hcdξ
  obtain ⟨w, hw₀, hw₁, hwTrace⟩ := exists_timeTestGraph hT hcdξ hcddξ hdξ
  have hParts := H1_inner_time_parts hT w η
  rw [hw₀, hw₁, hwTrace, hwTrace, hη₀, inner_zero_right, sub_zero] at hParts
  have hNormal :
      ⟪continuousTimeL2 hcddξ, (η : Graph T Space).fst⟫ +
        ⟪continuousTimeL2 (hH.clm_apply hcξ), (η : Graph T Space).fst⟫ = 0 := by
    rw [L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner (continuousTimeL2 hcddξ) (η : Graph T Space).fst)
        (L2.integrable_inner (continuousTimeL2 (hH.clm_apply hcξ)) (η : Graph T Space).fst)]
    calc
      _ = ∫ _ : ℝ, (0 : ℝ) ∂timeMeasure T := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc,
          continuousTimeL2_ae hcddξ, continuousTimeL2_ae (hH.clm_apply hcξ),
          trace_ae_eq hT η] with t ht hdd hHξ hη
        let t' : Icc (0 : ℝ) T := ⟨t, Ioc_subset_Icc_self ht⟩
        rw [hdd, hHξ, hη, traceExtension, projIcc_of_mem _ t'.property,
          ← inner_add_left, hODE t t'.property, real_inner_smul_left,
          hTangent t', mul_zero]
      _ = 0 := integral_zero _ _
  change _ + _ = ⟪dξ T, trace hT η (rightEndpoint hT.le)⟫ at hParts
  linarith only [hParts, hNormal]

end ChaplyginBlowup.Ray
