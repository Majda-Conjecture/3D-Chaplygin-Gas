import ChaplyginBlowup.AcousticCutoffConvolutionStrongLimit
import ChaplyginBlowup.AcousticFamilyStrongMixedLimit
import ChaplyginBlowup.AcousticFamilyKineticObservation
import ChaplyginBlowup.SpatialMollifiedContinuousTrace

/-! Remove the same spatial mollifier from all components of the
physical cutoff, retaining the joint observation at the initial time. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 7000000 in
/-- The uniform bound for the actual common spatial smoothing gives
the same estimate of the cutoff array with its original closed traces. -/
theorem family_cutoff_mixed_estimate_of_spatial_approximation {A : Type*} [Fintype A]
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    {U : A → Variables ℝ} (hU : ∀ a, (U a).Sobolev (timeMeasure T))
    (hp : ∀ a, MemLp (U a).p 2 ((timeMeasure T).prod volume))
    (hq : ∀ a, MemLp (U a).q 2 ((timeMeasure T).prod volume))
    (P Ψ : A → Trace T ScalarL2) (Q : A → Trace T SpatialL2)
    (hP : ∀ a, ∀ᵐ t ∂timeMeasure T, (fun x => ((U a).spatialCut R).p (t,x)) =ᵐ[volume] traceToLp hT (P a) t)
    (hΨ : ∀ a, ∀ᵐ t ∂timeMeasure T, (fun x => ((U a).spatialCut R).potential (t,x)) =ᵐ[volume] traceToLp hT (Ψ a) t)
    (hSupport : ∀ a (t : Icc (0:ℝ) T), ∀ᵐ x ∂volume,
      x ∉ tsupport (outerCutoff R) → P a t x = 0 ∧ Ψ a t x = 0)
    (hPL : ∀ a, Tendsto (fun n => spatialMollifiedTrace n (P a)) atTop (𝓝 (P a)))
    (hQL : ∀ a, Tendsto (fun n => spatialMollifiedTrace n (Q a)) atTop (𝓝 (Q a)))
    (hObs : ∀ a (n : ℕ) (t : Icc (0:ℝ) T),
      let κ := spatialSmoothingTest n
      ((spatialMollifiedTrace n (P a) t : Space → ℝ) =ᵐ[volume]
        spatialConvolution κ (fun y => traceExtension hT (P a) t y)) ∧
      ((spatialMollifiedTrace n (Q a) t : Space → Space) =ᵐ[volume]
        gradient (spatialConvolution κ (fun y => traceExtension hT (Ψ a) t y))))
    (C M : ℝ≥0∞) (hC : C ≠ ⊤) :
    let τ := timeMeasure T
    let V (n : ℕ) (a : A) := Variables.ofFields
      (fun z => spatialConvolution (spatialSmoothingTest n) (fun x => traceExtension hT (P a) z.1 x) z.2)
      (fun z => spatialConvolution (spatialSmoothingTest n) (fun x => traceExtension hT (Ψ a) z.1 x) z.2)
    let E (t : Icc (0:ℝ) T) := familyKineticObservation (fun a => P a t) (fun a => Q a t)
    let obs (n : ℕ) (t : Icc (0:ℝ) T) := familyKineticSliceNorm (V n) t
    (∀ᶠ n : ℕ in atTop, (⨆ t, obs n t)+localEnergy τ (componentNorm fun a => (V n a).size) ≤
      C*(obs n (leftEndpoint hT)+M)) →
    (⨆ t, E t)+localEnergy τ (componentNorm fun a => ((U a).spatialCut R).size) ≤ C*(E (leftEndpoint hT)+M) := by
  intro τ V E obs hBound
  have hApprox (a : A) := cutoff_spatialConvolution_state_l2_errors hT hR (hU a) (hp a) (hq a)
    (P a) (Ψ a) (hP a) (hΨ a) (hSupport a)
  have hP' (a : A) (t : Icc (0:ℝ) T) : Tendsto (fun n => spatialMollifiedTrace n (P a) t) atTop (𝓝 (P a t)) :=
    ((continuous_eval_const t).tendsto (P a)).comp (hPL a)
  have hQ' (a : A) (t : Icc (0:ℝ) T) : Tendsto (fun n => spatialMollifiedTrace n (Q a) t) atTop (𝓝 (Q a t)) :=
    ((continuous_eval_const t).tendsto (Q a)).comp (hQL a)
  have hE (t : Icc (0:ℝ) T) : Tendsto (fun n => obs n t) atTop (𝓝 (E t)) := by
    refine (familyKineticObservation_tendsto (fun a => hP' a t) (fun a => hQ' a t)).congr fun n => ?_
    exact (familyKineticSliceNorm_eq_of_representatives (V n) t
      (fun a => spatialMollifiedTrace n (P a) t) (fun a => spatialMollifiedTrace n (Q a) t)
      (fun a => (hObs a n t).1.symm) (fun a => (hObs a n t).2.symm)).symm
  have hR' : Tendsto (fun n => C*(obs n (leftEndpoint hT)+M)) atTop
      (𝓝 (C*(E (leftEndpoint hT)+M))) :=
    ((ENNReal.continuous_const_mul hC).tendsto _).comp ((hE (leftEndpoint hT)).add tendsto_const_nhds)
  have hCut (a : A) : ((U a).spatialCut R).Sobolev ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    simpa only [timeMeasure,restrict_Ioc_eq_restrict_Icc] using (hU a).spatialCut_preserves hR
  simp only [τ,timeMeasure,restrict_Ioc_eq_restrict_Icc] at hApprox hBound ⊢
  exact family_mixed_bound_of_observation_l2_errors (fun a => (U a).spatialCut R) V E obs _ hCut
    (fun n a => (hApprox a).1 n) hE (fun a => (hApprox a).2.1) (fun a => (hApprox a).2.2.1)
    (fun a => (hApprox a).2.2.2) hBound hR'

end ChaplyginBlowup.Acoustic
