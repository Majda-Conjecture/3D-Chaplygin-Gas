import ChaplyginBlowup.AcousticIntegralBalance
import ChaplyginBlowup.MorawetzIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integrate both forced identities over the same finite time interval, keeping the difference of the radial momenta at the endpoints. -/
noncomputable section
open Set MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic

private theorem compact_slab_balance {a b : ℝ} (hab : a ≤ b) {U V : SpaceTime → ℝ} {D : ℝ → ℝ}
    (hU : Continuous U) (hV : Continuous V) (dU : ∀ t x, HasDerivAt (fun s => U (s,x)) (V (t,x)) t)
    {K : Set Space} (hK : IsCompact K) (hs : ∀ t, Function.support (fun x => U (t,x)) ⊆ K)
    (hD : ∀ t ∈ Icc a b, HasDerivAt (fun s => ∫ x, U (s,x)) (D t) t) :
    IntegrableOn D (Icc a b) volume ∧ (∫ t in Icc a b, D t) = (∫ x, U (b,x)) - ∫ x, U (a,x) := by
  let rate (t : ℝ) := ∫ x, V (t,x)
  have hrate (s : ℝ) : HasDerivAt (fun t => ∫ x, U (t,x)) (rate s) s :=
    (differentiate_compact_integral hU hV dU hK hs s).2
  have hr : Continuous rate := by
    have he : rate = fun t => ∫ x in K, V (t,x) := by
      funext t
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
      intro x hx
      have hu : (fun s => U (s,x)) = fun _ : ℝ => 0 :=
        funext fun y => Function.notMem_support.mp (fun h => hx (hs y h))
      have hd := dU t x
      rw [hu] at hd
      exact hd.unique (hasDerivAt_const t 0)
    rw [he]
    exact continuous_parametric_integral_of_continuous (f := fun t x => V (t,x)) hV hK
  have he : rate =ᵐ[volume.restrict (Icc a b)] D := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with t ht
    exact (hrate t).unique (hD t ht)
  refine ⟨(hr.continuousOn.integrableOn_compact isCompact_Icc).congr he,?_⟩
  rw [← integral_congr_ae he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hrate t) (hr.intervalIntegrable a b)

/-- Smooth spatially compact solutions used before the passage to the energy class.
Both differential equations are imposed at the points of the specified closed interval. -/
structure CompactAcousticOn (I : Set ℝ) (c p ψ f G : SpaceTime → ℝ) (v : SpaceTime → Space) : Prop where
  sound : ContDiff ℝ ∞ c
  nonzero : ∀ z, c z ≠ 0
  velocity : ContDiff ℝ ∞ v
  pressure : ContDiff ℝ ∞ p
  potential : ContDiff ℝ ∞ ψ
  support : ∃ K : Set Space, IsCompact K ∧ ∀ t, tsupport (fun x => p (t,x)) ∪ tsupport (fun x => ψ (t,x)) ⊆ K
  pressure_eq : ∀ t ∈ I, ∀ x, timePartial p (t,x) =
    divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + G (t,x)
  potential_eq : ∀ t ∈ I, ∀ x, timePartial ψ (t,x) =
    scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + f (t,x)

variable {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}

theorem potentialSource_differentiable_of_contDiffOne_background
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ) {t : ℝ}
    (hEq : ∀ x, timePartial ψ (t,x) =
      scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + f (t,x)) :
    Differentiable ℝ (fun x => f (t,x)) := by
  let slice (x : Space) : SpaceTime := (t,x)
  have hs : ContDiff ℝ 1 slice := contDiff_const.prodMk contDiff_id
  let b (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x))
  have hp₁ : ContDiff ℝ 1 p := hp.of_le (by simp)
  have hg : ContDiff ℝ 1 (spatialGradient ψ) := (smooth_spatialGradient hψ).of_le (by simp)
  have hd : ContDiff ℝ 1 (timePartial ψ) := (smooth_timePartial hψ).of_le (by simp)
  have hb : ContDiff ℝ 1 b := (((hc.comp hs).pow 3).mul (hp₁.comp hs)).sub
    ((hv.comp hs).inner ℝ (hg.comp hs))
  have he : (fun x => f (t,x)) = fun x => timePartial ψ (t,x) - b x := by
    funext x
    exact eq_sub_of_add_eq' (hEq x).symm
  rw [he]
  exact ((hd.comp hs).sub hb).differentiable (by simp)

theorem CompactAcousticOn.source_differentiable (h : CompactAcousticOn I c p ψ f G v) {t : ℝ} (ht : t ∈ I) :
    Differentiable ℝ (fun x => f (t,x)) :=
  potentialSource_differentiable_of_contDiffOne_background
    (h.sound.of_le (by simp)) (h.velocity.of_le (by simp)) h.pressure h.potential (h.potential_eq t ht)

def energyRateOn (c p ψ f G : SpaceTime → ℝ) (v : SpaceTime → Space) (t : ℝ) : ℝ :=
  ∫ x, coefficientRate (c (t,x)) (timePartial c (t,x)) (fderiv ℝ v (t,x) (1,0)) (spatialGradient ψ (t,x)) (p (t,x)) +
    ⟪vectorFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)),gradient (fun y => f (t,y)) x⟫ +
    scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x))*G (t,x)

def momentumRateOn (R : ℝ) (c p ψ f G : SpaceTime → ℝ) (v : SpaceTime → Space) (t : ℝ) : ℝ :=
  (∫ x, morawetzVolumeRate R (fun y => c (t,y)) (fun y => p (t,y)) (fun y => ψ (t,y))
    (fun y => f (t,y)) (fun y => G (t,y)) (fun y => v (t,y)) x) -
    (1/(2*R^2)) * ∫ x, (c (t,x))⁻¹*(ψ (t,x))^2 ∂surfaceMeasure R

/-- Exact changes on every closed subinterval; the two integrals may have either sign. -/
theorem slab_balances_of_contDiffOne_background
    (hc : ContDiff ℝ 1 c) (hc₀ : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    {K : Set Space} (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x => p (t,x)) ∪ tsupport (fun x => ψ (t,x)) ⊆ K)
    (hP : ∀ t ∈ I, ∀ x, timePartial p (t,x) =
      divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + G (t,x))
    (hΨ : ∀ t ∈ I, ∀ x, timePartial ψ (t,x) =
      scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + f (t,x))
    {a b R : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ I) (hR : 0 < R) :
    IntegrableOn (energyRateOn c p ψ f G v) (Icc a b) volume ∧
    (∫ t in Icc a b, energyRateOn c p ψ f G v t) = totalEnergy c p ψ v b-totalEnergy c p ψ v a ∧
    IntegrableOn (momentumRateOn R c p ψ f G v) (Icc a b) volume ∧
    (∫ t in Icc a b, momentumRateOn R c p ψ f G v t) = radialMomentum R p ψ b-radialMomentum R p ψ a := by
  have hsource {t : ℝ} (ht : t ∈ I) : Differentiable ℝ (fun x => f (t,x)) :=
    potentialSource_differentiable_of_contDiffOne_background hc hv hp hψ (hΨ t ht)
  have hE : ContDiff ℝ 1 (energyDensity c p ψ v) :=
    energyDensity_contDiff (by simp) hc hc₀ (hp.of_le (by simp)) hψ hv
  have hEt : Continuous (timePartial (energyDensity c p ψ v)) :=
    (hE.continuous_fderiv (by simp)).clm_apply continuous_const
  have E := compact_slab_balance (D := energyRateOn c p ψ f G v) hab hE.continuous hEt
    (fun s x => slice_derivative (hE.differentiable (by simp) (s,x))) hK (energyDensity_support hψ c v hs)
    (fun t ht => (totalEnergy_hasDerivAt_of_contDiffOne_background hc hc₀ hv hp hψ hK hs t
      (hsource (hI ht)) (hP t (hI ht)) (hΨ t (hI ht))).2)
  refine ⟨E.1,E.2,?_⟩
  let W (z : SpaceTime) := radialWeight R z.2*(p z*spaceDilation ψ z)
  have hw := (radialWeight_lipschitz hR).continuous.comp (continuous_snd (X := ℝ) (Y := Space))
  have hd := (smooth_spaceDilation hψ).continuous
  have hW : Continuous W := hw.mul (hp.continuous.mul hd)
  have hM : Continuous (momentumRate R p ψ) := hw.mul (((smooth_timePartial hp).continuous.mul hd).add
    (hp.continuous.mul (smooth_spaceDilation (smooth_timePartial hψ)).continuous))
  have dW (s : ℝ) (x : Space) : HasDerivAt (fun t => W (t,x)) (momentumRate R p ψ (s,x)) s :=
    ((slice_derivative (hp.differentiable (by simp) (s,x))).mul
      (spaceDilation_time_derivative hψ s x)).const_mul (radialWeight R x)
  have hpK (s : ℝ) : Function.support (fun x => p (s,x)) ⊆ K :=
    fun _ hx => hs s (.inl (subset_tsupport _ hx))
  have hWK (s : ℝ) : Function.support (fun x => W (s,x)) ⊆ K := by
    intro x hx
    exact hpK s (fun hz => hx (by simp [W,hz]))
  apply compact_slab_balance hab hW hM dW hK hWK
  intro t ht
  have eqQ (x : Space) : spatialGradient ψ (t,x) = gradient (fun y => ψ (t,y)) x :=
    spatialGradient_slice (hψ.differentiable (by simp) _)
  have hπ := hP t (hI ht)
  have hφ := hΨ t (hI ht)
  simp only [eqQ] at hπ hφ
  have hψK : HasCompactSupport (fun x => ψ (t,x)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (fun _ hx => hs t (.inr hx))
  have sl : ContDiff ℝ 1 (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  exact (morawetz_hasDerivAt_of_contDiffOne_background hR hp hψ hK hpK t hψK (hc.comp sl)
    (fun x => hc₀ (t,x)) (hv.comp sl) (hsource (hI ht)) hπ hφ).2

theorem CompactAcousticOn.slab_balances (h : CompactAcousticOn I c p ψ f G v)
    {a b R : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ I) (hR : 0 < R) :
    IntegrableOn (energyRateOn c p ψ f G v) (Icc a b) volume ∧
    (∫ t in Icc a b, energyRateOn c p ψ f G v t) = totalEnergy c p ψ v b-totalEnergy c p ψ v a ∧
    IntegrableOn (momentumRateOn R c p ψ f G v) (Icc a b) volume ∧
    (∫ t in Icc a b, momentumRateOn R c p ψ f G v t) = radialMomentum R p ψ b-radialMomentum R p ψ a := by
  obtain ⟨K,hK,hs⟩ := h.support
  exact slab_balances_of_contDiffOne_background (h.sound.of_le (by simp)) h.nonzero (h.velocity.of_le (by simp))
    h.pressure h.potential hK hs h.pressure_eq h.potential_eq hab hI hR

end ChaplyginBlowup.Acoustic
