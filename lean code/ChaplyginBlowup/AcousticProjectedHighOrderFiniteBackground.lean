import ChaplyginBlowup.AcousticProjectedHighOrder
import ChaplyginBlowup.AcousticFamilyWeakFiniteBackground

/-! The source-dependent top-order estimates on the finite-time background. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

set_option maxHeartbeats 3800000 in
/-- The same radial head and tail absorption on a finite-time
background. Every prefix uses the actual weak balances and the
original closed energy curve, retaining the additional ordinary rate. -/
theorem weak_family_high_order_radial_estimate_finite_background {cMin cMax ν K : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) (hK : 0 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T amp rate : ℝ},
      0 ≤ T → 0 ≤ amp → 0 ≤ rate →
      ∀ (U F Z S : A → Variables ℝ)
        {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
        {E : A → ℝ → EnergySpace},
      let τ := (volume : Measure ℝ).restrict (Icc 0 T)
      let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
      (∀ i, (U i).Sobolev τ) → (∀ i, (F i).Sobolev τ) →
      (∀ i, (Z i).Sobolev τ) →
      (∀ i, ContinuousOn (E i) (Icc 0 T)) →
      (∀ i t, t ∈ Icc 0 T → (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      Measurable c →
      ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ᵐ t ∂TimeSobolev.timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).p
        (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F i).p+(Z i).p+(S i).p)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).potential 0 (fun w =>
        scalarFlux (c w) (v w) ((U i).q w) ((U i).p w) +
          ((F i).potential+(Z i).potential+(S i).potential) w)) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
      (∀ t ∈ Icc 0 T, ∀ k : ℝ, 0 ≤ k →
        let τt := (volume : Measure ℝ).restrict (Icc 0 t)
        ∃ P Q : A → Variables ℝ,
          (∀ i, (P i).Sobolev τt ∧ (Q i).Sobolev τt ∧ (S i).p = (P i).p + (Q i).p ∧
            (S i).potential =ᵐ[τt.prod volume] (P i).potential + (Q i).potential) ∧
          ordinaryNorm τt (familyKinetic P) ≤ ENNReal.ofReal K *
            (ENNReal.ofReal (amp*k+rate) * ordinaryNorm τt (familyKinetic U)) ∧
          sourceNorm τt (familyKinetic Q) ≤ ENNReal.ofReal K *
            ((2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
              localEnergy τt (familyKinetic U))) →
      (localEnergy τ (componentNorm fun i => (U i).size) ≠ ⊤ ∨
        ∃ b : ℝ, 0 ≤ b ∧ ∀ r ∈ Ioi (0:ℝ), B r ≤ b) →
      ordinaryNorm τ (familyKinetic F) ≠ ⊤ → sourceNorm τ (familyKinetic Z) ≠ ⊤ →
      (⨆ t : Icc 0 T, familyKineticSliceNorm U t) +
        localEnergy τ (componentNorm fun i => (U i).size) ≤
      ENNReal.ofReal (C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate)) *
        (familyKineticSliceNorm U 0 + (ordinaryNorm τ (familyKinetic F) + sourceNorm τ (familyKinetic Z))) := by
  obtain ⟨δ,C₀,hδ,hC₀,hEst⟩ := weak_family_energy_mixed_estimate_finite_background h₀ h₁ hν hsub
  obtain ⟨C,hC,hBound⟩ := weak_family_high_order_radial_estimate_of_mixed_bounds hC₀ hK
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T amp rate hT hAmp hrate U F Z S c v B E τ L4 hU hF hZ he hrep mc hc hv hSpatial hP hΨ
    hcoeff hodd htD hxD mB hmono hpos henv hBfin hsplit hPrior hord hwei
  refine hBound hT hAmp hrate U F Z S hF hZ he hrep hP hΨ ?_ mB hBfin hsplit hPrior hord hwei
  intro t ht F' Z' σ hF' hZ' pi ps
  have hI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hI' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hνt : (volume : Measure ℝ).restrict (Icc 0 t) ≤ τ := Measure.restrict_mono_set volume hI
  have hSpatial' := hSpatial.filter_mono (ae_mono
    (Measure.restrict_mono_set (volume : Measure ℝ) (Ioc_subset_Ioc_right ht.2)))
  exact hEst ht.1 U F' Z'
    (fun i => sobolev_measure_mono hνt (hU i)) hF' hZ' (fun i => (he i).mono hI)
    (fun i r hr => hrep i r (hI hr)) mc (hc.mono (Set.prod_mono hI Subset.rfl))
    (hv.mono (Set.prod_mono hI Subset.rfl)) hSpatial'
    pi ps (fun r hr => hcoeff r (hI hr)) (fun r hr => hodd r (hI' hr))
    (fun r hr => htD r (hI' hr)) (fun r hr => hxD r (hI' hr)) hmono (fun r _ => hpos r) henv

end ChaplyginBlowup.Acoustic
