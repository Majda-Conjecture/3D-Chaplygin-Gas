import ChaplyginBlowup.AcousticFiniteCompactFamilyEstimate
import ChaplyginBlowup.AcousticClosedMixedSourceWork

/-! Use the closed-time energy law and the radial law of each physical
spatial approximation as one array, with the actual two source norms. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 6500000 in
/-- The acoustic constant for a common spatial smoothing is uniform in
the finite index set. Both laws see the actual summed pressure and
potential sources and are evaluated on the original closed interval. -/
theorem family_spatialConvolution_mixed_estimate_of_laws {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {T : ℝ} (hT : 0 < T) (P Ψ : A → Trace T ScalarL2) (κ : ScalarTest)
      {K : Set Space}, IsCompact K →
      (∀ a (t : Icc (0:ℝ) T), ∀ᵐ x ∂volume, x ∉ K → P a t x = 0) →
      (∀ a (t : Icc (0:ℝ) T), ∀ᵐ x ∂volume, x ∉ K → Ψ a t x = 0) →
    ∀ {c : SpaceTime → ℝ} {G f : A → SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ},
      Measurable c → ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, v (t,-x) = -v (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
    ∀ F W : A → Variables ℝ,
      let τ := timeMeasure T
      (∀ a, (F a).Sobolev τ) → (∀ a, (W a).Sobolev τ) →
      ordinaryNorm τ (familyKinetic F) ≠ ⊤ → sourceNorm τ (familyKinetic W) ≠ ⊤ →
      (∀ a, ∀ᵐ t ∂τ, ∀ᵐ x ∂volume,
        G a (t,x) = (F a+W a).p (t,x) ∧ gradient (fun y => f a (t,y)) x = (F a+W a).q (t,x) ∧
          f a (t,x) = (F a+W a).potential (t,x)) →
      let p (a : A) (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le (P a) z.1 y) z.2
      let ψ (a : A) (z : SpaceTime) := spatialConvolution κ (fun y => traceExtension hT.le (Ψ a) z.1 y) z.2
      let U (a : A) := Variables.ofFields (p a) (ψ a)
      let V (a : A) := Variables.ofFields (G a) (f a)
      let E (a : A) (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) ((U a).q (t,x)) ((U a).p (t,x))
      let rate (a : A) (t : ℝ) := ∫ x,
        coefficientRate (c (t,x)) (deriv (fun s => c (s,x)) t) (deriv (fun s => v (s,x)) t)
          ((U a).q (t,x)) ((U a).p (t,x)) + energyWork c v (U a) (V a) (t,x)
      (∀ a t, t ∈ Icc 0 T → (∫ r in 0..t, rate a r) = E a t-E a 0) →
      (∀ R : ℝ, 0 < R → ∀ a,
        let M (t : ℝ) := ∫ x, radialWeight R x*(p a (t,x)*dilation (fun y => ψ a (t,y)) x)
        let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p a (z.1,x))
          (fun x => ψ a (z.1,x)) (fun x => v (z.1,x)) z.2
        bulkMass τ R c (U a)+surfaceMass τ R c (U a) ≤ ‖M 0‖ₑ+‖M T‖ₑ+
          ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R (U a) (V a) (t,x)‖ₑ) ∂volume ∂τ) →
      (⨆ t : Icc 0 T, familyKineticL2 p ψ t)+
        localEnergy τ (componentNorm fun a => (U a).size) ≤ ENNReal.ofReal C*
        (familyKineticL2 p ψ 0+(ordinaryNorm τ (familyKinetic F)+sourceNorm τ (familyKinetic W))) := by
  obtain ⟨δ,C,hδ,hC,hEstimate⟩ := finite_compact_family_mixed_estimate_from_balances h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T hT P Ψ κ K hK hPs hΨs c G f v B mc hc hv hb ho hDt hDx hm hn hSmall F W τ
    hF hW hFfin hWfin hRep p ψ U V E rate hEnergy hRad
  have hRead (a : A) := spatialConvolution_acoustic_state_readout hT.le (P a) (Ψ a) κ hK (hPs a) (hΨs a)
  have hLaw (a : A) :=
    closed_mixed_laws_of_source_components hT.le (F a) (W a) (hRep a) (hEnergy a) (fun R hR => hRad R hR a)
  have hClosed (a : A) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ r in 0..t, ∫ x, coefficientEnergyWork c v (U a) (r,x) + energyWork c v (U a) (F a+W a) (r,x)) =
        E a t-E a 0 := by
    rw [← (hLaw a).1 t ht,intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1]
    apply integral_congr_ae
    have hRestrict : (volume : Measure ℝ).restrict (Ioc 0 t) ≤ τ :=
      Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    filter_upwards [(closedSlab_timeSlice_deriv_ae_eq_fderiv hc).filter_mono (ae_mono hRestrict),
      (closedSlab_timeSlice_deriv_ae_eq_fderiv hv).filter_mono (ae_mono hRestrict)] with r hcr hvr
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change _ = coefficientRate (c (r,x)) (deriv (fun s => c (s,x)) r) (deriv (fun s => v (s,x)) r) _ _ + _
      rw [hcr x,hvr x]
      rfl
  refine hEstimate hT mc hc hv hb ho hDt hDx hm hn hSmall F W ?_ hF hW hFfin hWfin ?_ ?_ ?_
    hClosed (fun R hR a => (hLaw a).2 R hR)
  · intro a
    obtain ⟨_,hU,_,_,_,_,_⟩ := hRead a
    exact hU
  · intro a
    obtain ⟨_,_,hp,hq,hψ,_,_⟩ := hRead a
    exact ⟨hp,hq,hψ⟩
  · intro a t ht
    obtain ⟨_,_,_,_,_,_,hSmooth⟩ := hRead a
    exact (hSmooth t).2.2.1
  · intro a
    obtain ⟨hS,_,_,_,_,hSupp,_⟩ := hRead a
    exact ⟨_,hS,hSupp⟩

end ChaplyginBlowup.Acoustic
