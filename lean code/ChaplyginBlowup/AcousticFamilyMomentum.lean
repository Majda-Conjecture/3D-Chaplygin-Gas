import ChaplyginBlowup.AcousticFamilyEnergy
import ChaplyginBlowup.AcousticFamilyMorawetz
import ChaplyginBlowup.AcousticMomentumCosts

/-! Sum the volume terms, surface terms, and endpoint momenta in the higher-order radial momentum identities at a common radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A : Type*} [Fintype A]

def familyKineticL2 (p ψ : A → SpaceTime → ℝ) (t : ℝ) : ℝ≥0∞ :=
  eLpNorm (fun x => componentNorm (fun a => (Variables.ofFields (p a) (ψ a)).kinetic) (t,x)) 2 volume

theorem CompactAcousticOn.continuous_spatial_gradient {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ}
    {v : SpaceTime → Space} (h : CompactAcousticOn I c p ψ f G v) :
    Continuous (Variables.ofFields p ψ).q := by
  have hq : (Variables.ofFields p ψ).q = spatialGradient ψ :=
    funext (fun z => (spatialGradient_slice (h.potential.differentiable (by simp) z)).symm)
  rw [hq]
  exact (smooth_spatialGradient h.potential).continuous

theorem familyKineticL2_sq {I : Set ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {p ψ f G : A → SpaceTime → ℝ} (h : ∀ a, CompactAcousticOn I c (p a) (ψ a) (f a) (G a) v)
    (t : ℝ) : (familyKineticL2 p ψ t)^2 = ∑ a, (kineticL2 (p a) (ψ a) t)^2 := by
  apply componentNorm_l2_sq
  intro a
  have ht : Continuous (fun x : Space => (t,x)) := continuous_const.prodMk continuous_id
  exact ((((h a).pressure.continuous.comp ht).pow 2).add
    (((h a).continuous_spatial_gradient.comp ht).norm.pow 2)).sqrt.aestronglyMeasurable

private theorem radial_envelope_meas {B : ℝ → ℝ} (hm : AntitoneOn B (Ioi 0)) :
    Measurable (fun x : Space => B ‖x‖) := by
  apply measurable_of_measurable_on_compl_singleton 0
  let ν (x : {x : Space | x ≠ 0}) : Ioi (0:ℝ) := ⟨‖x.val‖,norm_pos_iff.mpr x.property⟩
  have cn : Continuous (fun x : {x : Space | x ≠ 0} => ‖x.val‖) := continuous_subtype_val.norm
  have hν : Measurable ν := (cn.subtype_mk (fun x => norm_pos_iff.mpr x.property)).measurable
  have he : Antitone (fun r : Ioi (0:ℝ) => B r) := fun r s hrs => hm r.property s.property hrs
  exact he.measurable.comp hν

private theorem radialTest_meas {τ : Measure ℝ} {F : Variables ℝ}
    (hq : AEStronglyMeasurable F.q (τ.prod volume)) (hu : AEStronglyMeasurable F.potential (τ.prod volume))
    {R : ℝ} (hR : 0 < R) :
    AEStronglyMeasurable (F.radialTest R) (τ.prod volume) := by
  have hw : AEStronglyMeasurable (fun z : SpaceTime => radialWeight R z.2) (τ.prod volume) :=
    ((radialWeight_lipschitz hR).continuous.comp continuous_snd).aestronglyMeasurable
  have hX : AEStronglyMeasurable (fun z : SpaceTime => radialMultiplier R z.2) (τ.prod volume) :=
    hw.smul continuous_snd.aestronglyMeasurable
  exact (hX.inner (𝕜 := ℝ) hq).add (hw.mul hu)

private theorem split_momentumWork {R : ℝ} {f g G H : SpaceTime → ℝ} (U : Variables ℝ)
    {t : ℝ} (hf : Differentiable ℝ (fun x => f (t,x)))
    (hg : Differentiable ℝ (fun x => g (t,x))) (x : Space) :
    momentumWork R U (.ofFields (G+H) (f+g)) (t,x) =
      momentumWork R U (.ofFields G f + .ofFields H g) (t,x) := by
  change (G (t,x)+H (t,x))*U.radialTest R (t,x)+U.p (t,x)*(_+_) =
    (G (t,x)+H (t,x))*U.radialTest R (t,x)+U.p (t,x)*(_+_)
  change _ + _*(⟪_,gradient (fun y => f (t,y)+g (t,y)) x⟫+_) = _
  rw [gradient_sum hf hg x]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The geometric coercivity uses the physical sound speed on the actual slab. -/
theorem family_localEnergy_sq_le_window (s T : ℝ) {cMin cMax : ℝ} (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax)
    (c : SpaceTime → ℝ) (U : A → Variables ℝ)
    (hc : ∀ t ∈ Icc s T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax) (mc : Measurable c)
    (mp : ∀ a, Measurable (U a).p) (mq : ∀ a, Measurable (U a).q) (mu : ∀ a, Measurable (U a).potential) :
    let τ := volume.restrict (Icc s T)
    (localEnergy τ (componentNorm fun a => (U a).size))^2 ≤
      (ENNReal.ofReal (4/min (cMin^3) cMax⁻¹)+2*ENNReal.ofReal cMax) *
        (⨆ R : Ioi (0:ℝ), ∑ a, (bulkMass τ R c (U a) + surfaceMass τ R c (U a))) := by
  intro τ
  let C (z : SpaceTime) := min cMax (max cMin (c z))
  have mC : Measurable C := measurable_const.min (measurable_const.max mc)
  have hC (z : SpaceTime) : cMin ≤ C z ∧ C z ≤ cMax := ⟨le_min h₁ (le_max_left ..),min_le_left ..⟩
  have onI {t : ℝ} (ht : t ∈ Icc s T) (x : Space) : C (t,x) = c (t,x) := by
    simp only [C,max_eq_right (hc t ht x).1,min_eq_right (hc t ht x).2]
  have tm : ∀ᵐ t ∂τ, t ∈ Icc s T := ae_restrict_mem (μ := volume) measurableSet_Icc
  have tm' : ∀ᵐ z : SpaceTime ∂τ.prod volume, z.1 ∈ Icc s T := Measure.quasiMeasurePreserving_fst.ae tm
  have eb (R : ℝ) (a : A) : bulkMass τ R C (U a) = bulkMass τ R c (U a) := by
    apply lintegral_congr_ae
    filter_upwards [tm'] with z hz
    exact congrArg (fun u : ℝ => ENNReal.ofReal (radialBulk R u⁻¹ (u^3) ((U a).p z) z.2 ((U a).q z)))
      (onI hz z.2)
  have es (x : Space) (a : A) : (∫⁻ t, surfaceDensity C (U a) (t,x) ∂τ) =
      ∫⁻ t, surfaceDensity c (U a) (t,x) ∂τ := by
    apply lintegral_congr_ae
    filter_upwards [tm] with t ht
    simp only [surfaceDensity,onI ht x]
  simpa only [eb,surfaceMass,es] using
    family_localEnergy_sq_le_morawetz τ h₀ (h₀.trans_le h₁) C U hC mC mp mq mu

set_option maxHeartbeats 600000 in
theorem family_mixed_positiveMass {s T cMin cMax : ℝ} (hT : s ≤ T) (h₀ : 0 < cMin)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {p ψ f g G H : A → SpaceTime → ℝ} {B : ℝ → ℝ}
    (h : ∀ a, CompactAcousticOn (Icc s T) c (p a) (ψ a) (f a+g a) (G a+H a) v)
    (hc : ∀ t ∈ Icc s T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x))
    (ho : ∀ t ∈ Icc s T, ∀ x, v (t,-x) = -v (t,x))
    (hd : ∀ t ∈ Icc s T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hf : ∀ a t, t ∈ Icc s T → Differentiable ℝ (fun x => f a (t,x)))
    (hg : ∀ a t, t ∈ Icc s T → Differentiable ℝ (fun x => g a (t,x)))
    (hF : ∀ a, (Variables.ofFields (G a) (f a)).Sobolev (volume.restrict (Icc s T)))
    (hH : ∀ a, (Variables.ofFields (H a) (g a)).Sobolev (volume.restrict (Icc s T))) :
    let τ := volume.restrict (Icc s T)
    let U (a : A) := Variables.ofFields (p a) (ψ a)
    let L := localEnergy τ (componentNorm fun a => (U a).size)
    let N := ⨆ t : Icc s T, familyKineticL2 p ψ t
    (⨆ R : Ioi (0:ℝ), ∑ a, (bulkMass τ R c (U a) + surfaceMass τ R c (U a))) ≤ 6*N^2 +
      (ENNReal.ofReal (3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1) *
        (2*eLpNorm B 1 (volume.restrict (Ioi 0))*L^2) +
        9*ENNReal.ofReal (workConstant cMin cMax) *
          (N*ordinaryNorm τ (componentNorm fun a => (Variables.ofFields (G a) (f a)).kinetic) +
            L*sourceNorm τ (componentNorm fun a => (Variables.ofFields (H a) (g a)).kinetic))) := by
  intro τ U L N
  let F (a : A) := Variables.ofFields (G a) (f a)
  let V (a : A) := Variables.ofFields (H a) (g a)
  let C := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let E (a : A) (z : SpaceTime) := ENNReal.ofReal C * (ENNReal.ofReal (B ‖z.2‖)*‖(U a).size z‖ₑ^2)
  have hU (a : A) := (h a).sobolev_fields τ
  have tm : ∀ᵐ t ∂τ, t ∈ Icc s T := ae_restrict_mem (μ := volume) measurableSet_Icc
  have cb := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space))).ae tm |>.mono
    (fun z hz => hc z.1 hz z.2)
  have me (a : A) : AEMeasurable (E a) (τ.prod volume) :=
    aemeasurable_const.mul (((radial_envelope_meas hm).comp measurable_snd |>.ennreal_ofReal.aemeasurable).mul
      ((hU a).size_meas.enorm.pow_const 2))
  have meb : (∫⁻ z, ∑ a, E a z ∂τ.prod volume) ≤ ENNReal.ofReal C *
      (2*eLpNorm B 1 (volume.restrict (Ioi 0))*L^2) := by
    simp_rw [E, ← Finset.mul_sum, ← componentNorm_enorm_sq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (quadratic_envelope τ _ hm hn) _
  apply iSup_le
  intro rad
  let R : ℝ := rad
  have hR : 0 < R := rad.property
  let W (a : A) := momentumWork R (U a) (F a+V a)
  have mw (a : A) : AEMeasurable (fun z => ‖W a z‖ₑ) (τ.prod volume) :=
    (((hF a).p_meas.add (hH a).p_meas).mul (radialTest_meas (hU a).q_meas (hU a).potential_meas hR) |>.add
      ((hU a).p_meas.mul (radialTest_meas ((hF a).q_meas.add (hH a).q_meas)
        ((hF a).potential_meas.add (hH a).potential_meas) hR))).enorm
  have mws : (∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume) ≤
      9*ENNReal.ofReal (workConstant cMin cMax) *
        (N*ordinaryNorm τ (componentNorm fun a => (F a).kinetic) +
          L*sourceNorm τ (componentNorm fun a => (V a).kinetic)) := by
    have src := family_mixed_source_work τ h₀ hR c v cb U F V hU hF hH
    refine (lintegral_mono (fun z => Finset.sum_le_sum fun a _ => le_add_of_nonneg_left
      (show 0 ≤ ‖energyWork c v (U a) (F a+V a) z‖ₑ from bot_le))).trans ?_
    exact src.trans (mul_le_mul_right (add_le_add_left (mul_le_mul_left (peakNorm_le_window s T _) _) _) _)
  let P (a : A) := radialMomentum R (p a) (ψ a)
  have endpoint (t : Icc s T) : (∑ a, ‖P a t‖ₑ) ≤ 3*N^2 := by
    calc
      _ ≤ ∑ a, 3 * (kineticL2 (p a) (ψ a) t)^2 :=
        Finset.sum_le_sum fun a _ => (h a).momentum_endpoint t hR
      _ = 3 * (familyKineticL2 p ψ t)^2 := by rw [familyKineticL2_sq h, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_right (ENNReal.pow_le_pow_left
        (le_iSup (fun r : Icc s T => familyKineticL2 p ψ r) t)) _
  have point (a : A) : bulkMass τ R c (U a)+surfaceMass τ R c (U a) ≤
      ‖P a s‖ₑ+‖P a T‖ₑ + ∫⁻ z, (E a z+‖W a z‖ₑ) ∂τ.prod volume := by
    refine ((h a).positive_costs hT Subset.rfl hR (fun t ht x => h₀.trans_le (hc t ht x).1)).trans
      (add_le_add_right ?_ _)
    rw [lintegral_prod (fun z => E a z+‖W a z‖ₑ) ((me a).add (mw a))]
    apply lintegral_mono_ae
    filter_upwards [tm] with t ht
    apply lintegral_mono_ae
    have sl : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
    have er := ae_morawetzRemainder_bound (p := fun x => p a (t,x)) (ψ := fun x => ψ a (t,x))
      hR h₀ (((h a).sound.comp sl).differentiable (by simp))
      (((h a).velocity.comp sl).differentiable (by simp)) (ho t ht)
      (fun x => (hc t ht x).1) (fun x => (hc t ht x).2.1)
      (fun x => (hd t ht x).1) (fun x => (hd t ht x).2)
    filter_upwards [er, volume.ae_ne (0:Space)] with x hx hx₀
    rw [split_momentumWork (U a) (hf a t ht) (hg a t ht) x]
    apply add_le_add_left
    dsimp only [E]
    rw [(U a).size_enorm_square, ← ENNReal.ofReal_mul (hn _ (norm_pos_iff.mpr hx₀)),
      ← ENNReal.ofReal_mul hC, ← ofReal_norm, Real.norm_eq_abs]
    simpa only [C,U,Variables.radial,Variables.ofFields,Function.comp_def,mul_assoc] using ENNReal.ofReal_le_ofReal hx
  have costs : (∑ a, ∫⁻ z, (E a z+‖W a z‖ₑ) ∂τ.prod volume) =
      (∫⁻ z, ∑ a, E a z ∂τ.prod volume)+(∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume) := by
    rw [← lintegral_finsetSum' Finset.univ (f := fun a z => E a z+‖W a z‖ₑ)
      (fun a _ => (me a).add (mw a))]
    simp_rw [Finset.sum_add_distrib]
    exact lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun a _ => me a) _
  refine (Finset.sum_le_sum fun a _ => point a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun a => ‖P a s‖ₑ), costs]
  apply add_le_add
  · exact (add_le_add (endpoint ⟨s,left_mem_Icc.mpr hT⟩) (endpoint ⟨T,right_mem_Icc.mpr hT⟩)).trans_eq (by ring)
  · exact add_le_add meb mws

end ChaplyginBlowup.Acoustic
