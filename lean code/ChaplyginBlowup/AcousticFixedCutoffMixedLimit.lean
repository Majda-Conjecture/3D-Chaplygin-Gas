import ChaplyginBlowup.AcousticCutoffConvolutionStrongLimit
import ChaplyginBlowup.AcousticStrongMixedLimit
import ChaplyginBlowup.AcousticKineticSpatialObservation
import ChaplyginBlowup.SpatialMollifiedContinuousTrace

/-! Remove the space-only smoothing from the same cutoff solution,
taking the trace at every closed time and local energy on each shell. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 4600000 in
/-- Transfer the estimate of the actual spatial approximation to its
original fixed cutoff. The closed-time trace norm at the initial
observation is retained with the same constant. -/
theorem cutoff_mixed_estimate_of_spatial_approximation {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {U : Variables ℝ} (hU : U.Sobolev (timeMeasure T))
    (hp : MemLp U.p 2 ((timeMeasure T).prod volume)) (hq : MemLp U.q 2 ((timeMeasure T).prod volume))
    (P Ψ : Trace T ScalarL2) (Q : Trace T SpatialL2)
    (hP : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).p (t,x)) =ᵐ[volume] traceToLp hT P t)
    (hΨ : ∀ᵐ t ∂timeMeasure T, (fun x => (U.spatialCut R).potential (t,x)) =ᵐ[volume] traceToLp hT Ψ t)
    (hSupport : ∀ t : Icc (0:ℝ) T, ∀ᵐ x ∂volume, x ∉ tsupport (outerCutoff R) → P t x = 0 ∧ Ψ t x = 0)
    (hPL : Tendsto (fun n => spatialMollifiedTrace n P) atTop (𝓝 P))
    (hQL : Tendsto (fun n => spatialMollifiedTrace n Q) atTop (𝓝 Q))
    (hObs : ∀ n : ℕ, ∀ t : Icc (0:ℝ) T,
      let κ := spatialSmoothingTest n
      ((spatialMollifiedTrace n P t : Space → ℝ) =ᵐ[volume]
        spatialConvolution κ (fun y => traceExtension hT P t y)) ∧
      ((spatialMollifiedTrace n Q t : Space → Space) =ᵐ[volume]
        gradient (spatialConvolution κ (fun y => traceExtension hT Ψ t y))))
    (C M : ℝ≥0∞) (hC : C ≠ ⊤) :
    let τ := timeMeasure T
    let V (n : ℕ) := Variables.ofFields
      (fun z => spatialConvolution (spatialSmoothingTest n) (fun x => traceExtension hT P z.1 x) z.2)
      (fun z => spatialConvolution (spatialSmoothingTest n) (fun x => traceExtension hT Ψ z.1 x) z.2)
    let E (t : Icc (0:ℝ) T) := ‖acousticScalarInsert (P t)+acousticVectorInsert (Q t)‖ₑ
    let obs (n : ℕ) (t : Icc (0:ℝ) T) := eLpNorm (fun x => (V n).kinetic (t,x)) 2 volume
    (∀ᶠ n : ℕ in atTop, (⨆ t, obs n t)+localEnergy τ (V n).size ≤ C*(obs n (leftEndpoint hT)+M)) →
    (⨆ t, E t)+localEnergy τ (U.spatialCut R).size ≤ C*(E (leftEndpoint hT)+M) := by
  intro τ V E obs hBound
  obtain ⟨hV,hP₀,hQ₀,hR₀⟩ := cutoff_spatialConvolution_state_l2_errors hT hR hU hp hq P Ψ hP hΨ hSupport
  have hP' (t : Icc (0:ℝ) T) : Tendsto (fun n => spatialMollifiedTrace n P t) atTop (𝓝 (P t)) :=
    ((continuous_eval_const t).tendsto P).comp hPL
  have hQ' (t : Icc (0:ℝ) T) : Tendsto (fun n => spatialMollifiedTrace n Q t) atTop (𝓝 (Q t)) :=
    ((continuous_eval_const t).tendsto Q).comp hQL
  have hE (t : Icc (0:ℝ) T) : Tendsto (fun n => obs n t) atTop (𝓝 (E t)) := by
    have h := ((acousticScalarInsert.continuous.tendsto (P t)).comp (hP' t)).add
      ((acousticVectorInsert.continuous.tendsto (Q t)).comp (hQ' t))
    apply h.enorm.congr
    intro n
    exact (kinetic_norm_eq_of_spatial_representatives (V n) t
      (spatialMollifiedTrace n P t) (spatialMollifiedTrace n Q t) (hObs n t).1.symm (hObs n t).2.symm).symm
  have hR' : Tendsto (fun n => C*(obs n (leftEndpoint hT)+M)) atTop
      (𝓝 (C*(E (leftEndpoint hT)+M))) :=
    ((ENNReal.continuous_const_mul hC).tendsto _).comp ((hE (leftEndpoint hT)).add tendsto_const_nhds)
  have hCut : (U.spatialCut R).Sobolev ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    simpa only [timeMeasure,restrict_Ioc_eq_restrict_Icc] using hU.spatialCut_preserves hR
  simp only [τ,timeMeasure,restrict_Ioc_eq_restrict_Icc] at hV hP₀ hQ₀ hR₀ hBound ⊢
  exact mixed_bound_of_observation_l2_errors (U.spatialCut R) V E obs _ hCut hV hE hP₀ hQ₀ hR₀ hBound hR'

end ChaplyginBlowup.Acoustic
