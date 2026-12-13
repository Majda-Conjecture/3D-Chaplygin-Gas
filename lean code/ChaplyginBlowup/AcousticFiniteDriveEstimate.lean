import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticCanonicalFiniteEnergyBound
import ChaplyginBlowup.AcousticFeedbackEnergy
import ChaplyginBlowup.AcousticForceMassNorm

/-! Uniform local energy of the actual acoustic drive at finite joint regularity. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Dyadic Helmholtz

set_option maxHeartbeats 7000000 in
theorem acousticDrive_feedbackBound_finite_background {cMin cMax ν : ℝ}
    (hMin : 0 < cMin) (hMax : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {T : ℝ} (hT : 0 < T) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
        {f : SpaceTime → ℝ} {F J : SpaceTime → Space},
        let τ := timeMeasure T
        let σ := τ.prod (volume : Measure Space)
        let ρ (t : ℝ) (x : Space) := (c (t,x))⁻¹
        let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
        let fp (z : SpaceTime) := (c z^2)⁻¹*f z
        let P := ENNReal.ofReal massEstimateConstant
        let L₁ (B : ℝ → ℝ) := eLpNorm B 1 (volume.restrict (Ioi 0))
        ∀ Z : AcousticDriveSolution T hT c v f (F+J),
          (∀ t, 0 < ρ t 0) → Measurable (Function.uncurry ρ) →
          (∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
          MemLp F 2 σ → MemLp J 2 σ → AEStronglyMeasurable fp σ →
          MemLp γ ⊤ σ → MemLp (velocitySkew v) ⊤ σ →
          Measurable c →
          ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
          ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
          (∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
          (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
          (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
          ∀ B : ℝ → ℝ, AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
          (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
          (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
            ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
          (∀ᵐ z ∂σ, 0 < ‖z.2‖ → ‖velocitySkew v z‖ ≤ B ‖z.2‖ ∧ |γ z| ≤ B ‖z.2‖) →
          L₁ B ≤ ENNReal.ofReal δ → ENNReal.ofReal C*((4+2*P)*L₁ B) ≤ (2:ℝ≥0∞)⁻¹ →
          (⨆ t : Icc 0 T, Z.state.kineticSliceNorm t) + localEnergy τ Z.state.size ≤
            2*ENNReal.ofReal C*(ordinaryNorm τ fp+P*ordinaryNorm τ F+P*sourceNorm τ J) := by
  obtain ⟨δ,C,hδ,hC,hEst⟩ := acoustic_zeroTrace_mixed_energy_finite_background hMin hMax hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT c v f F J τ σ ρ γ fp P L₁ Z hρ₀ hρ hSmall hF hJ hf hγ hΩ
    mc hc hv hSpatial hBd hOdd B hMono hB hDt hDx hCoeff hEnv hFeedback
  let U := Z.state
  let H := Z.source
  have hProjected : IsMassSource τ ρ (fun z => F z+(J z-velocitySkew v z (U.q z))) H := by
    apply Z.vector_source.congr_raw
    exact Eventually.of_forall fun z => by
      change F z+J z-velocitySkew v z (U.q z) = F z+(J z-velocitySkew v z (U.q z))
      abel
  apply acoustic_feedbackEnergy_bound hρ₀ hρ hSmall U H Z.source_sobolev Z.state_l2 Z.source_l2
    hf hγ hF hJ (acoustic_skewSource_memLp U Z.state_l2 hΩ) hProjected Z.scalar_source
    hB hMono hCoeff hFeedback
  intro V W hV hW hPressure hPotential
  have hΨ : (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+H.potential z) =ᵐ[σ]
      fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+(V.potential+W.potential) z := by
    filter_upwards [hPotential] with z hz
    rw [hz]
  exact hEst hT U V W Z.energyTrace Z.state_sobolev Z.state_l2 hV hW Z.zero_trace Z.trace_rep
    mc hc hv hSpatial hBd hOdd hDt hDx hMono hB hEnv Z.mass_equation Z.potential_equation hPressure hΨ

end ChaplyginBlowup.Acoustic
