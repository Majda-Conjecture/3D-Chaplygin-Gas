import ChaplyginBlowup.AcousticFamilyMassSources
import ChaplyginBlowup.AcousticFamilySourceSplit
import ChaplyginBlowup.AcousticTimeExtension

/-! Split the vector source before taking potentials. Uniqueness for the mass equation recovers the original weak equation from the two parts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

/-- Actual mass potential and gradient at almost every specified time. The
homogeneous Sobolev representatives are fixed by the weak mass equation. -/
def IsMassSource (τ : Measure ℝ) (ρ : ℝ → Space → ℝ)
    (J : SpaceTime → Space) (S : Variables ℝ) : Prop :=
  ∀ᵐ t ∂τ, ∃ H : VelocityL2, ∃ g : gradientSpace (volume : Measure Space),
    SolvesMassEquation (ρ t) H (potentialOf g,g.val) ∧
    ((fun x => J (t,x)) =ᵐ[volume] H) ∧
    ((fun x => S.q (t,x)) =ᵐ[volume] g.val) ∧
    ((fun x => S.potential (t,x)) =ᵐ[volume] potentialOf g)

theorem IsMassSource.mono {τ σ : Measure ℝ} (h : σ ≤ τ) {ρ : ℝ → Space → ℝ}
    {J : SpaceTime → Space} {S : Variables ℝ} (hS : IsMassSource τ ρ J S) : IsMassSource σ ρ J S :=
  ae_mono h hS

theorem IsMassSource.congr_raw {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    {J K : SpaceTime → Space} {S : Variables ℝ} (hS : IsMassSource τ ρ J S)
    (h : J =ᵐ[τ.prod volume] K) : IsMassSource τ ρ K S := by
  unfold IsMassSource at hS ⊢
  filter_upwards [hS, Measure.ae_ae_of_ae_prod h] with t hS ht
  obtain ⟨H,g,hsolve,hJ,hq,hp⟩ := hS
  change (fun x => J (t,x)) =ᵐ[volume] (fun x => K (t,x)) at ht
  exact ⟨H,g,hsolve,ht.symm.trans hJ,hq,hp⟩

/-- A gradient already in the homogeneous Sobolev space solves the mass
equation for its own gradient source, with any density. -/
theorem IsMassSource.of_canonical_gradient {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    {S : Variables ℝ} (hS : S.Sobolev τ) : IsMassSource τ ρ S.q S := by
  unfold IsMassSource
  filter_upwards [hS.slices] with t ht
  obtain ⟨g,hq,hφ⟩ := ht
  exact ⟨g.val,g,⟨potentialOf_mem g,fun _ => by simp⟩,hq,hq,hφ⟩

theorem IsMassSource.add {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {J K : SpaceTime → Space} {S V : Variables ℝ}
    (hS : IsMassSource τ ρ J S) (hV : IsMassSource τ ρ K V) :
    IsMassSource τ ρ (J+K) (S+V) := by
  unfold IsMassSource at hS hV ⊢
  filter_upwards [hS,hV] with t hS hV
  obtain ⟨H,g,he,eF,eq,ep⟩ := hS
  obtain ⟨H',g',he',eF',eq',ep'⟩ := hV
  have solve := SolvesMassEquation.add (h₀ t) (hρ t) (hb t) he he'
  have hp : potentialOf (g+g') = potentialOf g+potentialOf g' :=
    (unique_potential volume 1 (by simp) (g+g').property).unique (potentialOf_mem (g+g')) solve.1
  refine ⟨H+H',g+g',?_,?_,?_,?_⟩
  · rw [hp]
    exact solve
  · exact (eF.add eF').trans (Lp.coeFn_add H H').symm
  · exact (eq.add eq').trans (Lp.coeFn_add g.val g'.val).symm
  · rw [hp]
    exact (ep.add ep').trans (Lp.coeFn_add (potentialOf g) (potentialOf g')).symm

private theorem ae_eq_of_slices {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {τ : Measure ℝ} {f g : SpaceTime → E}
    (mf : AEStronglyMeasurable f (τ.prod volume)) (mg : AEStronglyMeasurable g (τ.prod volume))
    (h : ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[volume] fun x => g (t,x)) :
    f =ᵐ[τ.prod volume] g := by
  have mf' := mf.stronglyMeasurable_mk.measurable
  have mg' := mg.stronglyMeasurable_mk.measurable
  have heq : mf.mk f =ᵐ[τ.prod volume] mg.mk g := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mf' mg')).2
    filter_upwards [Measure.ae_ae_eq_curry_of_prod mf.ae_eq_mk,Measure.ae_ae_eq_curry_of_prod mg.ae_eq_mk,h]
      with t hf hg he
    exact hf.symm.trans (he.trans hg)
  exact mf.ae_eq_mk.trans (heq.trans mg.ae_eq_mk.symm)

private theorem IsMassSource.representatives_eq_slices {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {J : SpaceTime → Space} {S V : Variables ℝ}
    (hS : IsMassSource τ ρ J S) (hV : IsMassSource τ ρ J V) :
    ∀ᵐ t ∂τ, ((fun x => S.q (t,x)) =ᵐ[volume] fun x => V.q (t,x)) ∧
      ((fun x => S.potential (t,x)) =ᵐ[volume] fun x => V.potential (t,x)) := by
  unfold IsMassSource at hS hV
  filter_upwards [hS,hV] with t hS hV
  obtain ⟨H,g,he,eF,eq,ep⟩ := hS
  obtain ⟨H',g',he',eF',eq',ep'⟩ := hV
  have hH : H = H' := Lp.ext (eF.symm.trans eF')
  rw [← hH] at he'
  have h := (existsUnique_mass_equation (h₀ t) (hρ t) (hb t) H).unique he he'
  have hgrad : g.val = g'.val := congrArg Prod.snd h
  have hpot : potentialOf g = potentialOf g' := congrArg Prod.fst h
  rw [hgrad] at eq
  rw [hpot] at ep
  exact ⟨eq.trans eq'.symm, ep.trans ep'.symm⟩

theorem IsMassSource.gradient_ae_eq {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {J : SpaceTime → Space} {S V : Variables ℝ}
    (hS : IsMassSource τ ρ J S) (hV : IsMassSource τ ρ J V)
    (mS : AEStronglyMeasurable S.q (τ.prod volume))
    (mV : AEStronglyMeasurable V.q (τ.prod volume)) :
    S.q =ᵐ[τ.prod volume] V.q :=
  ae_eq_of_slices mS mV ((hS.representatives_eq_slices h₀ hρ hb hV).mono fun _ ht => ht.1)

theorem IsMassSource.potential_ae_eq {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {J : SpaceTime → Space} {S V : Variables ℝ}
    (hS : IsMassSource τ ρ J S) (hV : IsMassSource τ ρ J V)
    (mS : AEStronglyMeasurable S.potential (τ.prod volume))
    (mV : AEStronglyMeasurable V.potential (τ.prod volume)) :
    S.potential =ᵐ[τ.prod volume] V.potential :=
  ae_eq_of_slices mS mV ((hS.representatives_eq_slices h₀ hρ hb hV).mono fun _ ht => ht.2)

/-- Replacing a source by an almost everywhere equal representative on the
physical time interval does not change the distribution equation. -/
theorem WeakBalanceOn.source_congr_ae {I : Set ℝ} (hI : MeasurableSet I)
    {u b b' : SpaceTime → ℝ} {A₁ : SpaceTime → Space}
    (h : WeakBalanceOn I u A₁ b)
    (hb : b =ᵐ[((volume : Measure ℝ).restrict I).prod volume] b') :
    WeakBalanceOn I u A₁ b' := by
  intro φ hφ hK hφI
  have hmeasure : ((volume : Measure ℝ).restrict I).prod (volume : Measure Space) =
      (volume : Measure SpaceTime).restrict (Prod.fst ⁻¹' I) := by
    change ((volume : Measure ℝ).restrict I).prod (volume : Measure Space) =
      ((volume : Measure ℝ).prod (volume : Measure Space)).restrict (Prod.fst ⁻¹' I)
    rw [show Prod.fst ⁻¹' I = I ×ˢ (univ : Set Space) by ext z; simp,
      ← Measure.prod_restrict,Measure.restrict_univ]
  rw [hmeasure] at hb
  have he : balanceTest u A₁ b φ =ᵐ[volume] balanceTest u A₁ b' φ := by
    filter_upwards [(ae_restrict_iff' (hI.preimage measurable_fst)).1 hb] with z hz
    by_cases hmem : z ∈ Prod.fst ⁻¹' I
    · simp only [balanceTest,hz hmem]
    · have hs : z ∉ tsupport φ := fun hz => hmem (hφI hz)
      simp [balanceTest, image_eq_zero_of_notMem_tsupport hs]
  exact ⟨(h φ hφ hK hφI).1.congr he, (integral_congr_ae he).symm.trans (h φ hφ hK hφI).2⟩

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 2400000 in
/-- The two source pieces are actual solutions of the original mass potential
equation. Their sum recovers the potential of the unsplit vector source. -/
theorem mass_projected_family_radial_split (τ : Measure ℝ) [SFinite τ]
    {ρ : ℝ → Space → ℝ} (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {B : ℝ → ℝ} {k amp : ℝ} (hk : 0 ≤ k) (hAmp : 0 ≤ amp)
    (hB : ∀ r, 0 ≤ B r) (hm : AntitoneOn B (Ioi 0)) (mB : Measurable (fun z : SpaceTime => B ‖z.2‖))
    (U : SpaceTime → ℝ) (S : A → Variables ℝ) (J : A → SpaceTime → Space)
    (hS : ∀ a, (S a).Sobolev τ) (hMass : ∀ a, IsMassSource τ ρ (J a) (S a))
    (mJ : ∀ a, AEStronglyMeasurable (J a) (τ.prod volume))
    (hJ : ∀ z, componentNorm J z ≤ amp*B ‖z.2‖*‖U z‖)
    (hp : ∀ z, componentNorm (fun a => (S a).p) z ≤ amp*B ‖z.2‖*‖U z‖) :
    ∃ P Q : A → Variables ℝ,
      (∀ a, (P a).Sobolev τ ∧ (Q a).Sobolev τ ∧ (S a).p = (P a).p+(Q a).p ∧
        (S a).potential =ᵐ[τ.prod volume] ((P a).potential+(Q a).potential)) ∧
      ordinaryNorm τ (familyKinetic P) ≤ (1+ENNReal.ofReal massEstimateConstant) *
        (ENNReal.ofReal (amp*k) * ordinaryNorm τ U) ∧
      sourceNorm τ (familyKinetic Q) ≤ (1+ENNReal.ofReal massEstimateConstant) *
        ((2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
          localEnergy τ U) := by
  let p (a : A) := (S a).p
  have jSplit := family_radial_source_split_norms τ hk hAmp hB hm U J hJ
  have pSplit := family_radial_source_split_norms τ hk hAmp hB hm U p hp
  let J₁ (a : A) := sourceHead B k (J a)
  let J₂ (a : A) := sourceTail B k (J a)
  let p₁ (a : A) := sourceHead B k (p a)
  let p₂ (a : A) := sourceTail B k (p a)
  have m : Measurable (fun x : Space => B ‖x‖) := by
    have m₀ : Measurable (fun x : Space => ((0:ℝ),x)) := measurable_const.prodMk measurable_id
    have h := mB.comp m₀
    change Measurable (fun x : Space => B ‖x‖) at h
    exact h
  have mHead : Measurable (fun x : Space => min (B ‖x‖) k / B ‖x‖) :=
    (m.min measurable_const).div m
  have mTail : Measurable (fun x : Space => max (B ‖x‖-k) 0 / B ‖x‖) :=
    ((m.sub measurable_const).max measurable_const).div m
  have h_slice (a : A) : ∀ᵐ t ∂τ, MemLp (fun x => J₁ a (t,x)) 2 volume ∧
      MemLp (fun x => J₂ a (t,x)) 2 volume := by
    have exist := hMass a
    unfold IsMassSource at exist
    filter_upwards [exist] with t ht
    obtain ⟨H,_,_,hr,_,_⟩ := ht
    have hi : MemLp (fun x => J a (t,x)) 2 volume := (memLp_congr_ae hr).2 (Lp.memLp H)
    have m₁ : AEStronglyMeasurable (fun x => J₁ a (t,x)) (volume : Measure Space) := by
      change AEStronglyMeasurable (fun x => (min (B ‖x‖) k / B ‖x‖) • J a (t,x)) volume
      exact mHead.aestronglyMeasurable.smul hi.1
    have m₂ : AEStronglyMeasurable (fun x => J₂ a (t,x)) (volume : Measure Space) := by
      change AEStronglyMeasurable (fun x => (max (B ‖x‖-k) 0 / B ‖x‖) • J a (t,x)) volume
      exact mTail.aestronglyMeasurable.smul hi.1
    constructor
    · exact hi.norm.mono' m₁
        (Eventually.of_forall fun x => sourceHead_norm_le hk hB (J a) (t,x))
    · exact hi.norm.mono' m₂
        (Eventually.of_forall fun x => sourceTail_norm_le hk hB (J a) (t,x))
  obtain ⟨P,H,g,hP,ho,_⟩ := family_mass_acoustic_sources τ h₀ hρ hb p₁ J₁
    (fun a => sourceHead_meas mB k (hS a).p_meas) (fun a => sourceHead_meas mB k (mJ a))
    (fun a => (h_slice a).mono fun _ h => h.1)
  obtain ⟨Q,L,v,hQ,_,hw⟩ := family_mass_acoustic_sources τ h₀ hρ hb p₂ J₂
    (fun a => sourceTail_meas mB k (hS a).p_meas) (fun a => sourceTail_meas mB k (mJ a))
    (fun a => (h_slice a).mono fun _ h => h.2)
  have ρslice (t : ℝ) : AEMeasurable (ρ t) volume := (hρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hhalf (t : ℝ) : ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2 :=
    (hb t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  refine ⟨P,Q,?_,?_,?_⟩
  · intro a
    obtain ⟨he,hPS,hmP,hrepP⟩ := hP a
    obtain ⟨he',hQS,hmQ,hrepQ⟩ := hQ a
    have hmassP : IsMassSource τ ρ (J₁ a) (P a) :=
      hrepP.mono (fun t hr => ⟨H a t,g a t,hmP t,hr⟩)
    have hmassQ : IsMassSource τ ρ (J₂ a) (Q a) :=
      hrepQ.mono (fun t hr => ⟨L a t,v a t,hmQ t,hr⟩)
    have hsum : IsMassSource τ ρ (J a) (P a+Q a) := by
      rw [← show J₁ a+J₂ a = J a from funext (jSplit.1 a)]
      exact hmassP.add h₀ ρslice hhalf hmassQ
    refine ⟨hPS,hQS,?_,(hMass a).potential_ae_eq h₀ ρslice hhalf hsum
      (hS a).potential_meas (hPS.potential_meas.add hQS.potential_meas)⟩
    rw [he,he']
    exact (funext (pSplit.1 a)).symm
  · exact ho.trans ((add_le_add pSplit.2.1 (mul_le_mul_right jSplit.2.1 _)).trans_eq (by rw [add_mul,one_mul]))
  · exact hw.trans ((add_le_add pSplit.2.2 (mul_le_mul_right jSplit.2.2 _)).trans_eq (by rw [add_mul,one_mul]))

end ChaplyginBlowup.Acoustic
