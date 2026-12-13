import ChaplyginBlowup.AcousticCountedNorm

/-! Apply the same mass-weighted potential operator with the same density to each differentiated acoustic source. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A ι : Type*} [Fintype A] [MeasurableSpace ι]

private theorem mass_slice_bounds {ρ : Space → ℝ} (h₀ : 0 < ρ 0) (hm : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2) {H : VelocityL2}
    {g : gradientSpace (volume : Measure Space)} (h : SolvesMassEquation ρ H (potentialOf g,g.val)) :
    ‖g.val‖ₑ ≤ 3 * ‖H‖ₑ ∧ ‖radialPotential g‖ₑ ≤ 6 * ‖H‖ₑ := by
  let a := densityCoefficient ρ hm hb
  let k := sourceGradient a H
  have hk : SolvesMassEquation ρ H (potentialOf k,k.val) :=
    (solves_iff_physical h₀ hm hb H _).1 (normalized_solves (potentialOf_mem k))
  have he := (existsUnique_mass_equation h₀ hm hb H).unique h hk
  have hg : g = k := Subtype.ext (congrArg Prod.snd he)
  have hn : ‖g.val‖ ≤ 3 * ‖H‖ := hg ▸ normalized_bound a H
  have hr : ‖radialPotential g‖ ≤ 6 * ‖H‖ :=
    (radialPotential_bound g).trans (by linarith only [hn])
  constructor
  · simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ofReal_norm, ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal hn
  · simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6), ofReal_norm, ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal hr

private theorem ordinary_family_mass_bound (τ : Measure ι) {ρ : ι → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hm : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {H : A → ι → VelocityL2} {g : A → ι → gradientSpace (volume : Measure Space)}
    {F G : A → ι × Space → Space} {U : A → ι × Space → ℝ}
    (eF : ∀ a, ∀ᵐ t ∂τ, (fun x => F a (t,x)) =ᵐ[volume] H a t)
    (eG : ∀ a, ∀ᵐ t ∂τ, (fun x => G a (t,x)) =ᵐ[volume] (g a t).val)
    (eU : ∀ a, ∀ᵐ t ∂τ, (fun x => U a (t,x)) =ᵐ[volume] fun x => potentialOf (g a t) x / ‖x‖)
    (he : ∀ a t, SolvesMassEquation (ρ t) (H a t) (potentialOf (g a t),(g a t).val)) :
    ordinaryNorm τ (componentNorm G) + ordinaryNorm τ (componentNorm U) ≤
      9 * ordinaryNorm τ (componentNorm F) := by
  have slices : ∀ᵐ t ∂τ,
      (eLpNorm (fun x => componentNorm G (t,x)) 2 volume ≤
        3 * eLpNorm (fun x => componentNorm F (t,x)) 2 volume) ∧
      eLpNorm (fun x => componentNorm U (t,x)) 2 volume ≤
        6 * eLpNorm (fun x => componentNorm F (t,x)) 2 volume := by
    filter_upwards [ae_all_iff.2 eF, ae_all_iff.2 eG, ae_all_iff.2 eU] with t tf tg tu
    have tr (a : A) : (fun x => U a (t,x)) =ᵐ[volume] (radialPotential (g a t) : Space → ℝ) :=
      (tu a).trans (radialPotential_ae (g a t)).symm
    have mf (a : A) : AEStronglyMeasurable (fun x => F a (t,x)) volume :=
      (Lp.aestronglyMeasurable (H a t)).congr (tf a).symm
    have mg (a : A) : AEStronglyMeasurable (fun x => G a (t,x)) volume :=
      (Lp.aestronglyMeasurable (g a t).val).congr (tg a).symm
    have mr (a : A) : AEStronglyMeasurable (fun x => U a (t,x)) volume :=
      (Lp.aestronglyMeasurable (radialPotential (g a t))).congr (tr a).symm
    have bound (a : A) := mass_slice_bounds (h₀ t)
      (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable (hb t) (he a t)
    constructor
    · refine componentNorm_l2_le (u := fun a x => G a (t,x)) (v := fun a x => F a (t,x)) mg mf ?_
      intro a
      simpa only [eLpNorm_congr_ae (tg a), eLpNorm_congr_ae (tf a), ← Lp.enorm_def] using (bound a).1
    · refine componentNorm_l2_le (u := fun a x => U a (t,x)) (v := fun a x => F a (t,x)) mr mf ?_
      intro a
      simpa only [eLpNorm_congr_ae (tr a), eLpNorm_congr_ae (tf a), ← Lp.enorm_def] using (bound a).2
  have hG : ordinaryNorm τ (componentNorm G) ≤ 3 * ordinaryNorm τ (componentNorm F) := by
    rw [ordinaryNorm, ordinaryNorm, ← lintegral_const_mul' _ _ (by norm_num : (3:ℝ≥0∞) ≠ ∞)]
    exact lintegral_mono_ae (slices.mono fun _ h => h.1)
  have hU : ordinaryNorm τ (componentNorm U) ≤ 6 * ordinaryNorm τ (componentNorm F) := by
    rw [ordinaryNorm, ordinaryNorm, ← lintegral_const_mul' _ _ (by norm_num : (6:ℝ≥0∞) ≠ ∞)]
    exact lintegral_mono_ae (slices.mono fun _ h => h.2)
  exact (add_le_add hG hU).trans_eq (by rw [← add_mul]; norm_num)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The same normalized physical mass equation is solved at each time for
each component. The two displayed forcing bounds use one constant independent
of the number of components. -/
theorem family_mass_projection (τ : Measure ι) [SFinite τ] {ρ : ι → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (F : A → ι × Space → Space) (hF : ∀ a, AEStronglyMeasurable (F a) (τ.prod volume))
    (hs : ∀ a, ∀ᵐ t ∂τ, MemLp (fun x => F a (t,x)) 2 volume) :
    ∃ (H : A → ι → VelocityL2) (g : A → ι → gradientSpace (volume : Measure Space))
      (G : A → ι × Space → Space) (U : A → ι × Space → ℝ),
      (∀ a, StronglyMeasurable (H a) ∧ AEStronglyMeasurable (fun t => potentialOf (g a t)) τ ∧
        StronglyMeasurable (G a) ∧ StronglyMeasurable (U a) ∧
        (∀ᵐ t ∂τ, (fun x => F a (t,x)) =ᵐ[volume] H a t) ∧
        (∀ᵐ t ∂τ, (fun x => G a (t,x)) =ᵐ[volume] (g a t).val) ∧
        (∀ᵐ t ∂τ, (fun x => U a (t,x)) =ᵐ[volume] fun x => potentialOf (g a t) x / ‖x‖) ∧
        (∀ t, SolvesMassEquation (ρ t) (H a t) (potentialOf (g a t),(g a t).val) ∧
          ∀ z, SolvesMassEquation (ρ t) (H a t) z → z = (potentialOf (g a t),(g a t).val)) ∧
        (∀ᵐ t ∂τ, ∀ φ : ScalarTest,
          (∫ x, ρ t x * ⟪F a (t,x) - G a (t,x),gradient φ x⟫) = 0)) ∧
      ordinaryNorm τ (componentNorm G) + ordinaryNorm τ (componentNorm U) ≤
        ENNReal.ofReal massEstimateConstant * ordinaryNorm τ (componentNorm F) ∧
      sourceNorm τ (componentNorm G) + sourceNorm τ (componentNorm U) ≤
        ENNReal.ofReal massEstimateConstant * sourceNorm τ (componentNorm F) := by
  let σ := (Measure.count : Measure A).prod τ
  let density (z : A × ι) := ρ z.2
  have hd : Measurable (Function.uncurry density) :=
    hρ.comp (measurable_fst.snd.prodMk measurable_snd)
  obtain ⟨H,g,G,U,mH,mp,mG,mU,eF,eG,eU,hsol,hweak,_,hLE⟩ :=
    lemma_3_1 σ (ρ := density) (fun z => h₀ z.2) hd (fun z => hb z.2) (countedField F)
      ((aestronglyMeasurable_countedField_iff τ volume).2 hF) ((ae_count_prod_iff τ).2 hs)
  let G' (a : A) (z : ι × Space) := G ((a,z.1),z.2)
  let U' (a : A) (z : ι × Space) := U ((a,z.1),z.2)
  have mG' (a : A) : StronglyMeasurable (G' a) :=
    mG.comp_measurable ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have mU' (a : A) : StronglyMeasurable (U' a) :=
    mU.comp_measurable ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hF' (a : A) : ∀ᵐ t ∂τ, (fun x => F a (t,x)) =ᵐ[volume] H (a,t) := (ae_count_prod_iff τ).1 eF a
  have hG' (a : A) : ∀ᵐ t ∂τ, (fun x => G' a (t,x)) =ᵐ[volume] (g (a,t)).val := (ae_count_prod_iff τ).1 eG a
  have hU' (a : A) : ∀ᵐ t ∂τ, (fun x => U' a (t,x)) =ᵐ[volume] fun x => potentialOf (g (a,t)) x / ‖x‖ :=
    (ae_count_prod_iff τ).1 eU a
  refine ⟨fun a t => H (a,t), fun a t => g (a,t), G', U', ?_, ?_, ?_⟩
  · intro a
    exact ⟨mH.comp_measurable measurable_prodMk_left, (aestronglyMeasurable_count_prod_iff τ).1 mp a,
      mG' a, mU' a, hF' a, hG' a, hU' a, fun t => hsol (a,t), (ae_count_prod_iff τ).1 hweak a⟩
  · have hbound := ordinary_family_mass_bound τ h₀ hρ
        (fun t => (hb t).mono fun _ ht => ht.trans annularDensityThreshold_le_half)
        hF' hG' hU' (fun a t => (hsol (a,t)).1)
    refine hbound.trans (mul_le_mul_left ?_ _)
    simpa only [massEstimateConstant, ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal (le_max_left (9:ℝ) (9*(4*sourceProjectionConstant)))
  · change sourceNorm ((Measure.count : Measure A).prod τ) (countedField G') +
      sourceNorm ((Measure.count : Measure A).prod τ) (countedField U') ≤ _ at hLE
    rwa [countedField_sourceNorm τ G' (fun a => (mG' a).aestronglyMeasurable),
      countedField_sourceNorm τ U' (fun a => (mU' a).aestronglyMeasurable),
      countedField_sourceNorm τ F hF] at hLE

end ChaplyginBlowup.Acoustic
