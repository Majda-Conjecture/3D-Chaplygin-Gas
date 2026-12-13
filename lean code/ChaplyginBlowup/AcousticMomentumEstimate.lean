import ChaplyginBlowup.AcousticEnergyIncrement
import ChaplyginBlowup.AcousticMomentumCosts

/-! Estimate the contributions of both sources to the positive terms in the radial momentum identity on the same time interval. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace ContDiff
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem measurable_radius_envelope {B : ℝ → ℝ} (hm : AntitoneOn B (Ioi 0)) :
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

private theorem sum_work {a b R : ℝ} {f g G H : SpaceTime → ℝ} (U : Variables ℝ)
    (hf : ∀ t ∈ Icc a b, Differentiable ℝ (fun x => f (t,x)))
    (hg : ∀ t ∈ Icc a b, Differentiable ℝ (fun x => g (t,x))) {t : ℝ} (ht : t ∈ Icc a b) (x : Space) :
    momentumWork R U (.ofFields (G+H) (f+g)) (t,x) =
      momentumWork R U (.ofFields G f + .ofFields H g) (t,x) := by
  change (G (t,x)+H (t,x))*U.radialTest R (t,x)+U.p (t,x)*(_+_) =
    (G (t,x)+H (t,x))*U.radialTest R (t,x)+U.p (t,x)*(_+_)
  change _ + _*(⟪_,gradient (fun y => f (t,y)+g (t,y)) x⟫+_) = _
  rw [gradient_sum (hf t ht) (hg t ht) x]; rfl

/-- Uniform in the multiplier radius. Sound speed, oddness, and derivatives
of the coefficients are required only on the physical time window. -/
theorem CompactAcousticOn.mixed_positiveMass {a T cMin cMax : ℝ} (hT : a ≤ T) (h₀ : 0 < cMin)
    {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (h : CompactAcousticOn (Icc a T) c p ψ (f+g) (G+H) v)
    (hc : ∀ t ∈ Icc a T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x))
    (ho : ∀ t ∈ Icc a T, ∀ x, v (t,-x) = -v (t,x))
    (hd : ∀ t ∈ Icc a T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
      ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hf : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => f (t,x)))
    (hg : ∀ t ∈ Icc a T, Differentiable ℝ (fun x => g (t,x)))
    (hF : (Variables.ofFields G f).Sobolev (volume.restrict (Icc a T)))
    (hH : (Variables.ofFields H g).Sobolev (volume.restrict (Icc a T))) :
    let τ := volume.restrict (Icc a T)
    let U := Variables.ofFields p ψ
    let F := Variables.ofFields G f
    let V := Variables.ofFields H g
    let N := ⨆ t : Icc a T, kineticL2 p ψ t
    positiveMass τ c U ≤ 6*N^2 +
      (ENNReal.ofReal (3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1) *
        (2*eLpNorm B 1 (volume.restrict (Ioi 0))*(localEnergy τ U.size)^2) +
      9*ENNReal.ofReal (workConstant cMin cMax) *
       (N*ordinaryNorm τ F.kinetic+localEnergy τ U.size*sourceNorm τ V.kinetic)) := by
  intro τ U F V N
  have hU : U.Sobolev τ := by
    obtain ⟨K,hK,hS⟩ := h.support
    exact Variables.sobolev_ofFields τ h.pressure.continuous.aestronglyMeasurable h.potential
      (Eventually.of_forall fun t => hK.of_isClosed_subset (isClosed_tsupport _) (fun _ hx => hS t (.inr hx)))
  have tm : ∀ᵐ t ∂τ, t ∈ Icc a T := ae_restrict_mem (μ := volume) measurableSet_Icc
  have tm' : ∀ᵐ z : SpaceTime ∂τ.prod volume, z.1 ∈ Icc a T := Measure.quasiMeasurePreserving_fst.ae tm
  have cb := tm'.mono (fun z hz => hc z.1 hz z.2)
  have pk : peakNorm τ U.kinetic ≤ N := peakNorm_le_window a T U.kinetic
  let C := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let E (z : SpaceTime) := ENNReal.ofReal C*(ENNReal.ofReal (B ‖z.2‖)*‖U.size z‖ₑ^2)
  have hmE : AEMeasurable E (τ.prod volume) :=
    aemeasurable_const.mul (((measurable_radius_envelope hm).comp measurable_snd |>.ennreal_ofReal.aemeasurable).mul (hU.size_meas.enorm.pow_const 2))
  have integral_E : (∫⁻ z, E z ∂τ.prod volume) ≤ ENNReal.ofReal C *
      (2*eLpNorm B 1 (volume.restrict (Ioi 0))*(localEnergy τ U.size)^2) := by
    rw [show (∫⁻ z, E z ∂τ.prod volume) = _ from lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (quadratic_envelope τ U.size hm hn) _
  apply iSup_le
  intro rad
  let R : ℝ := rad
  have hR : 0 < R := rad.property
  let W := momentumWork R U (F+V)
  have test : AEStronglyMeasurable ((F+V).radialTest R) (τ.prod volume) :=
    radialTest_meas (hF.q_meas.add hH.q_meas) (hF.potential_meas.add hH.potential_meas) hR
  have hw : AEStronglyMeasurable W (τ.prod volume) :=
    ((hF.p_meas.add hH.p_meas).mul (radialTest_meas hU.q_meas hU.potential_meas hR)).add (hU.p_meas.mul test)
  have src := mixed_source_work τ h₀ hR c v cb U F V hU hF hH
  have src' : (∫⁻ z, ‖W z‖ₑ ∂τ.prod volume) ≤ 9*ENNReal.ofReal (workConstant cMin cMax)*
      (N*ordinaryNorm τ F.kinetic+localEnergy τ U.size*sourceNorm τ V.kinetic) := by
    refine (lintegral_mono (fun z => le_add_of_nonneg_left (show 0 ≤ ‖energyWork c v U (F+V) z‖ₑ from bot_le))).trans
      (src.trans (mul_le_mul_right (add_le_add_left (mul_le_mul_left pk _) _) _))
  have init := (h.momentum_endpoint a hR).trans (mul_le_mul_right
    (pow_le_pow_left' (le_iSup (fun t : Icc a T => kineticL2 p ψ t) ⟨a,left_mem_Icc.mpr hT⟩) 2) 3)
  have last := (h.momentum_endpoint T hR).trans (mul_le_mul_right
    (pow_le_pow_left' (le_iSup (fun t : Icc a T => kineticL2 p ψ t) ⟨T,right_mem_Icc.mpr hT⟩) 2) 3)
  refine (h.positive_costs hT Subset.rfl hR (fun t ht x => h₀.trans_le (hc t ht x).1)).trans ?_
  apply add_le_add
  · exact (add_le_add init last).trans_eq (by change 3*N^2+3*N^2 = 6*N^2; ring)
  · calc
      _ ≤ ∫⁻ t, ∫⁻ x, (E (t,x)+‖W (t,x)‖ₑ) ∂volume ∂τ := by
        apply lintegral_mono_ae
        filter_upwards [tm] with t ht
        apply lintegral_mono_ae
        have sl : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
        have e := ae_morawetzRemainder_bound (p := fun x => p (t,x)) (ψ := fun x => ψ (t,x)) hR h₀
          ((h.sound.comp sl).differentiable (by simp)) ((h.velocity.comp sl).differentiable (by simp)) (ho t ht)
          (fun x => (hc t ht x).1) (fun x => (hc t ht x).2.1) (fun x => (hd t ht x).1) (fun x => (hd t ht x).2)
        filter_upwards [e,volume.ae_ne (0:Space)] with x hx hx₀
        rw [sum_work U hf hg ht x]
        apply add_le_add_left
        have he := ENNReal.ofReal_le_ofReal hx
        change _ ≤ ENNReal.ofReal C*(ENNReal.ofReal (B ‖x‖)*‖U.size (t,x)‖ₑ^2)
        rw [U.size_enorm_square,← ENNReal.ofReal_mul (hn _ (norm_pos_iff.mpr hx₀)),← ENNReal.ofReal_mul hC,
          ← ofReal_norm,Real.norm_eq_abs]
        simpa only [C,U,Variables.radial,Variables.ofFields,Function.comp_def,mul_assoc] using he
      _ = ∫⁻ z, (E z+‖W z‖ₑ) ∂τ.prod volume := (lintegral_prod _ (hmE.add hw.enorm)).symm
      _ ≤ _ := by rw [lintegral_add_left' hmE]; exact add_le_add integral_E src'

/-- The geometric recovery uses only the sound bounds on the time interval.
Clamping outside that interval gives exactly the same volume and surface integrals. -/
theorem localEnergy_sq_le_window (a b : ℝ) {cMin cMax : ℝ} (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax)
    (c : SpaceTime → ℝ) (U : Variables ℝ) (hc : ∀ t ∈ Icc a b, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax)
    (mc : Measurable c) (mp : Measurable U.p) (mq : Measurable U.q) (mu : Measurable U.potential) :
    let τ := volume.restrict (Icc a b)
    (localEnergy τ U.size)^2 ≤ (ENNReal.ofReal (4/min (cMin^3) cMax⁻¹)+2*ENNReal.ofReal cMax)*positiveMass τ c U := by
  intro τ
  let C (z : SpaceTime) := min cMax (max cMin (c z))
  have mC : Measurable C := measurable_const.min (measurable_const.max mc)
  have hC (z : SpaceTime) : cMin ≤ C z ∧ C z ≤ cMax := ⟨le_min h₁ (le_max_left ..),min_le_left ..⟩
  have onI {t : ℝ} (ht : t ∈ Icc a b) (x : Space) : C (t,x) = c (t,x) := by
    simp only [C,max_eq_right (hc t ht x).1,min_eq_right (hc t ht x).2]
  have tm : ∀ᵐ t ∂τ, t ∈ Icc a b := ae_restrict_mem (μ := volume) measurableSet_Icc
  have tm' : ∀ᵐ z : SpaceTime ∂τ.prod volume, z.1 ∈ Icc a b := Measure.quasiMeasurePreserving_fst.ae tm
  have eq : positiveMass τ C U = positiveMass τ c U := by
    apply iSup_congr
    intro r
    have eb : bulkMass τ r C U = bulkMass τ r c U := by
      apply lintegral_congr_ae
      filter_upwards [tm'] with z hz
      exact congrArg (fun a : ℝ => ENNReal.ofReal (radialBulk r a⁻¹ (a^3) (U.p z) z.2 (U.q z))) (onI hz z.2)
    have es (x : Space) : (∫⁻ t, surfaceDensity C U (t,x) ∂τ) = ∫⁻ t, surfaceDensity c U (t,x) ∂τ := by
      apply lintegral_congr_ae
      filter_upwards [tm] with t ht
      simp only [surfaceDensity,onI ht x]
    simp only [eb,surfaceMass,es]
  rw [← eq]
  exact localEnergy_sq_le_morawetz τ h₀ (h₀.trans_le h₁) C U hC mC mp mq mu

end ChaplyginBlowup.Acoustic
