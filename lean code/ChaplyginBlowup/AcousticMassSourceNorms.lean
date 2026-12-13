import ChaplyginBlowup.AcousticMassSourceSplits

/-! Both mixed-norm estimates for the mass projection apply to the given homogeneous Sobolev representatives.
The same representatives also satisfy the estimates after restriction of the time measure. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic ChaplyginBlowup.Helmholtz

theorem ordinaryNorm_le_rate_of_ae {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : Measure ℝ}
    {f : SpaceTime → E} {g : SpaceTime → F} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ᵐ z ∂τ.prod volume, ‖f z‖ ≤ k * ‖g z‖) :
    ordinaryNorm τ f ≤ ENNReal.ofReal k * ordinaryNorm τ g := by
  unfold ordinaryNorm
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal k * eLpNorm (fun x => g (t,x)) 2 volume ∂τ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.ae_ae_of_ae_prod h] with t ht
      rw [← Real.enorm_of_nonneg hk, ← eLpNorm_const_smul]
      apply eLpNorm_mono_ae
      exact ht.mono fun x hx => by
        simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hk] using hx
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Construct a potential with the exact scalar source and the actual
projected gradient of the specified vector source. -/
theorem exists_family_mass_source (τ : Measure ℝ) [SFinite τ] {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (p : A → SpaceTime → ℝ) (J : A → SpaceTime → Space)
    (mp : ∀ i, AEStronglyMeasurable (p i) (τ.prod volume))
    (mJ : ∀ i, AEStronglyMeasurable (J i) (τ.prod volume))
    (hJ : ∀ i, ∀ᵐ t ∂τ, MemLp (fun x => J i (t,x)) 2 volume) :
    ∃ S : A → Variables ℝ, ∀ i, (S i).p = p i ∧ (S i).Sobolev τ ∧ IsMassSource τ ρ (J i) (S i) := by
  obtain ⟨S,H,g,hS,_,_⟩ := family_mass_acoustic_sources τ h₀ hρ hb p J mp mJ hJ
  refine ⟨S,fun i => ⟨(hS i).1,(hS i).2.1,?_⟩⟩
  exact (hS i).2.2.2.mono fun t ht => ⟨H i t,g i t,(hS i).2.2.1 t,ht⟩

set_option maxHeartbeats 1400000 in
/-- The bounds apply to any canonical representatives of the same actual
mass source, with a constant independent of the size of the family. -/
theorem family_mass_source_norms (τ : Measure ℝ) [SFinite τ] {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (S : A → Variables ℝ) (J : A → SpaceTime → Space)
    (hS : ∀ i, (S i).Sobolev τ) (hJ : ∀ i, IsMassSource τ ρ (J i) (S i))
    (mJ : ∀ i, AEStronglyMeasurable (J i) (τ.prod volume)) :
    ordinaryNorm τ (familyKinetic S) ≤ ordinaryNorm τ (componentNorm (fun i => (S i).p)) +
        ENNReal.ofReal massEstimateConstant * ordinaryNorm τ (componentNorm J) ∧
    sourceNorm τ (familyKinetic S) ≤ sourceNorm τ (componentNorm (fun i => (S i).p)) +
        ENNReal.ofReal massEstimateConstant * sourceNorm τ (componentNorm J) := by
  have hj (i : A) : ∀ᵐ t ∂τ, MemLp (fun x => J i (t,x)) 2 volume := by
    have hi := hJ i
    unfold IsMassSource at hi
    exact hi.mono fun _ ⟨H,_,_,he,_,_⟩ => (memLp_congr_ae he).2 (Lp.memLp H)
  obtain ⟨Q,H,g,hQ,ho,hw⟩ :=
    family_mass_acoustic_sources τ h₀ hρ hb (fun i => (S i).p) J (fun i => (hS i).p_meas) mJ hj
  have hhalf (t : ℝ) : ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2 :=
    (hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  have hslice (t : ℝ) : AEMeasurable (ρ t) volume :=
    (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have eq (i : A) : (S i).q =ᵐ[τ.prod volume] (Q i).q := by
    have hQi : IsMassSource τ ρ (J i) (Q i) :=
      (hQ i).2.2.2.mono fun t ht => ⟨H i t,g i t,(hQ i).2.2.1 t,ht⟩
    exact (hJ i).gradient_ae_eq h₀ hslice hhalf hQi (hS i).q_meas (hQ i).2.1.q_meas
  have ep (i : A) : (Q i).p = (S i).p := (hQ i).1
  have ek : familyKinetic S =ᵐ[τ.prod volume] familyKinetic Q := by
    filter_upwards [ae_all_iff.2 eq] with z hz
    simp only [familyKinetic, componentNorm, Variables.kinetic, ep, hz]
  have ew : sourceNorm τ (familyKinetic S) = sourceNorm τ (familyKinetic Q) := by
    unfold sourceNorm
    exact tsum_congr fun _ => congrArg (_ * ·) (eLpNorm_congr_ae (ae_restrict_of_ae ek))
  rw [ordinaryNorm_congr ek, ew]
  exact ⟨ho,hw⟩

end ChaplyginBlowup.Acoustic
