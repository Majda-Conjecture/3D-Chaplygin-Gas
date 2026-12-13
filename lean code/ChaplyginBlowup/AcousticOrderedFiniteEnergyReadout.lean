import ChaplyginBlowup.AcousticProjectedHighOrderFiniteBackground
import ChaplyginBlowup.AcousticOrderedEnergyReadout

/-! The ordered zero-trace estimate under the original finite
time regularity of the background. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 13000000 in
/-- Apply the finite-time radial absorption to the actual zero-data
acoustic array. The ordinary cost still measures the exact source
remainder and the radial split acts on the original weak equations. -/
theorem weak_ordered_acoustic_zeroTrace_energy_finite_background {cMin cMax ν : ℝ}
    (hMin : 0 < cMin) (hMax : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {T amp rate : ℝ} (hT : 0 < T), 0 ≤ amp → 0 ≤ rate →
      ∀ (U O S : A → Variables ℝ) (E : A → Trace T EnergySpace)
        {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ},
      let τ := timeMeasure T
      let I := Ioo (0:ℝ) T
      let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
      (∀ i, (U i).Sobolev τ) → (∀ i, (O i).Sobolev τ) →
      (∀ i, E i (leftEndpoint hT.le) = 0) →
      (∀ i (t : Icc 0 T), (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      Measurable c →
      ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ᵐ t ∂τ, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ i, WeakBalanceOn I (U i).p
        (fun z => vectorFlux (c z) (v z) ((U i).q z) ((U i).p z)) ((O i).p+(S i).p)) →
      (∀ i, WeakBalanceOn I (U i).potential 0
        (fun z => scalarFlux (c z) (v z) ((U i).q z) ((U i).p z)+
          ((O i).potential+(S i).potential) z)) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ I, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
      (∃ b : ℝ, 0 ≤ b ∧ ∀ r ∈ Ioi (0:ℝ), B r ≤ b) →
      (∀ t ∈ Icc 0 T, ∀ k : ℝ, 0 ≤ k →
        let σ := (volume : Measure ℝ).restrict (Icc 0 t)
        ∃ P Q : A → Variables ℝ,
          (∀ i, (P i).Sobolev σ ∧ (Q i).Sobolev σ ∧ (S i).p = (P i).p+(Q i).p ∧
            (S i).potential =ᵐ[σ.prod volume] (P i).potential+(Q i).potential) ∧
          ordinaryNorm σ (familyKinetic P) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            (ENNReal.ofReal (amp*k+rate)*ordinaryNorm σ (familyKinetic U)) ∧
          sourceNorm σ (familyKinetic Q) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            ((2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
              localEnergy σ (familyKinetic U))) →
      ∀ X : ℝ≥0∞, X ≠ ⊤ → ordinaryNorm τ (familyKinetic O) ≤ X →
        (⨆ t : Icc 0 T, familyKineticSliceNorm U t)+localEnergy τ (componentNorm fun i => (U i).size) ≤
        ENNReal.ofReal (C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate))*X := by
  obtain ⟨δ,C,hδ,hC,hEst⟩ := weak_family_high_order_radial_estimate_finite_background hMin hMax hν hsub
    acousticCombinedRadialConstant_pos
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T amp rate hT hAmp hRate U O S E c v B τ I L4 hU hO hE₀ hE mc hc hv hSpatial
    hP hΦ hcoeff hodd htD hxD mB hmono hpos henv hfin hB hs X hX hOX
  let Z : A → Variables ℝ := fun _ => ⟨0,0,0⟩
  have hτ : τ = (volume : Measure ℝ).restrict (Icc 0 T) := restrict_Ioc_eq_restrict_Icc
  have hZ (i : A) : (Z i).Sobolev τ := by
    refine ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,aestronglyMeasurable_const,?_⟩
    have hz : potentialOf (0 : gradientSpace (volume : Measure Space)) = 0 := by
      let g : gradientSpace (volume : Measure Space) := 0
      apply (unique_potential volume 1 (by simp) g.property).unique (potentialOf_mem g)
      exact (homogeneousSpace (volume : Measure Space)).zero_mem
    filter_upwards [] with t
    refine ⟨0,(Lp.coeFn_zero Space 2 (volume : Measure Space)).symm,?_⟩
    rw [hz]
    exact (Lp.coeFn_zero ℝ 6 (volume : Measure Space)).symm
  have hZZ : familyKinetic Z = 0 := by
    funext z
    simp [componentNorm,Z,Variables.kinetic]
  have hZnorm : sourceNorm τ (familyKinetic Z) = 0 := by
    rw [hZZ]
    simp [sourceNorm,shellL2]
  have hI₀ : familyKineticSliceNorm U 0 = 0 := by
    have hNorm := componentNorm_l2_eq_rpow (volume : Measure Space)
      (fun i x => (U i).kinetic (0,x)) (fun i => kinetic_slice_meas_of_pair (hE i (leftEndpoint hT.le)))
    have hUi (i : A) : (U i).kineticSliceNorm 0 = 0 := by
      have hi : (U i).kineticSliceNorm 0 = ‖E i (leftEndpoint hT.le)‖ₑ :=
        kineticSliceNorm_eq_of_ae (hE i (leftEndpoint hT.le))
      rw [hi,hE₀ i,enorm_zero]
    change familyKineticSliceNorm U 0 = (∑ i, ((U i).kineticSliceNorm 0)^2)^((2:ℝ)⁻¹) at hNorm
    rw [hNorm,show (∑ i, ((U i).kineticSliceNorm 0)^2) = 0 from by simp [hUi]]
    simp
  let V (i : A) := traceExtension hT.le (E i)
  have hV (i : A) : ContinuousOn (V i) (Icc 0 T) :=
    ((E i).continuous.comp continuous_projIcc).continuousOn
  have hVrep (i : A) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] V i t := by
    simpa only [V,traceExtension,projIcc_of_mem _ ht] using hE i ⟨t,ht⟩
  have ho : ordinaryNorm τ (familyKinetic O) ≠ ⊤ := ne_top_of_le_ne_top hX hOX
  rw [hτ] at hU hO hZ hZnorm ho hOX ⊢
  have hzfin : sourceNorm ((volume : Measure ℝ).restrict (Icc 0 T)) (familyKinetic Z) ≠ ⊤ := by
    rw [hZnorm]
    exact ENNReal.zero_ne_top
  have hBound := hEst hT.le hAmp hRate U O Z S hU hO hZ hV hVrep mc hc hv hSpatial
    (fun i => by simpa only [Z,add_zero] using hP i)
    (fun i => by simpa only [Z,add_zero] using hΦ i)
    hcoeff hodd htD hxD mB hmono hpos henv hfin hs (.inr hB) ho hzfin
  rw [hI₀,hZnorm,add_zero,zero_add] at hBound
  exact hBound.trans (mul_le_mul_right hOX _)

end ChaplyginBlowup.Acoustic
