import ChaplyginBlowup.AcousticFamilyMomentum
import ChaplyginBlowup.TimeSobolevSpace

/-! Keep the original common multiplier radius and sum the radial
positive costs and endpoint work before taking the radius supremum. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic Helmholtz TimeSobolev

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

/-- The actual spatial pressure and weak gradient of the family have
the original Euclidean sum inside the L² norm at each observation time. -/
theorem familyKineticL2_sq_of_spatialSlices {A : Type*} [Fintype A]
    {p ψ : A → SpaceTime → ℝ} {t : ℝ}
    (hp : ∀ a, Continuous (fun x => p a (t,x)))
    (hψ : ∀ a, ContDiff ℝ ∞ (fun x => ψ a (t,x))) :
    (familyKineticL2 p ψ t)^2 = ∑ a, (kineticL2 (p a) (ψ a) t)^2 := by
  apply componentNorm_l2_sq
  intro a
  exact (((hp a).pow 2).add ((smooth_gradient (hψ a)).continuous.norm.pow 2)).sqrt.aestronglyMeasurable

set_option maxHeartbeats 5500000 in
/-- The exact radial inequalities of a finite family of actual spatial
approximations give the manuscript array bound with no cardinality factor. -/
theorem family_closed_mixed_positiveMass {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T cMin cMax : ℝ} (hT : 0 ≤ T) (h₀ : 0 < cMin)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {p ψ : A → SpaceTime → ℝ} {B : ℝ → ℝ}
    (F V : A → Variables ℝ)
    (hU : ∀ a, (Variables.ofFields (p a) (ψ a)).Sobolev (timeMeasure T))
    (hF : ∀ a, (F a).Sobolev (timeMeasure T)) (hV : ∀ a, (V a).Sobolev (timeMeasure T))
    (hEnd : ∀ a t, t ∈ Icc 0 T →
      Continuous (fun x => p a (t,x)) ∧ HasCompactSupport (fun x => p a (t,x)) ∧
      ContDiff ℝ ∞ (fun x => ψ a (t,x)) ∧ HasCompactSupport (fun x => ψ a (t,x)))
    (hc : ∀ᵐ t ∂timeMeasure T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x))
    (hd : ∀ᵐ t ∂timeMeasure T,
      Differentiable ℝ (fun x => c (t,x)) ∧ Differentiable ℝ (fun x => v (t,x)) ∧
      (∀ x, v (t,-x) = -v (t,x)) ∧ ∀ x : Space,
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    let τ := timeMeasure T
    let U (a : A) := Variables.ofFields (p a) (ψ a)
    let L := localEnergy τ (componentNorm fun a => (U a).size)
    let N := ⨆ t : Icc 0 T, familyKineticL2 p ψ t
    (∀ (R : ℝ), 0 < R → ∀ a,
      let M (t : ℝ) := ∫ x, radialWeight R x*(p a (t,x)*dilation (fun y => ψ a (t,y)) x)
      let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p a (z.1,x))
        (fun x => ψ a (z.1,x)) (fun x => v (z.1,x)) z.2
      bulkMass τ R c (U a)+surfaceMass τ R c (U a) ≤ ‖M 0‖ₑ+‖M T‖ₑ+
        ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R (U a) (F a+V a) (t,x)‖ₑ) ∂volume ∂τ) →
    (⨆ R : Ioi (0:ℝ), ∑ a, (bulkMass τ R c (U a)+surfaceMass τ R c (U a))) ≤ 6*N^2+
      (ENNReal.ofReal (3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1) *
        (2*eLpNorm B 1 (volume.restrict (Ioi 0))*L^2) +
        9*ENNReal.ofReal (workConstant cMin cMax) *
          (N*ordinaryNorm τ (componentNorm fun a => (F a).kinetic) +
            L*sourceNorm τ (componentNorm fun a => (V a).kinetic))) := by
  intro τ U L N hMass
  let C := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let E (a : A) (z : SpaceTime) := ENNReal.ofReal C*(ENNReal.ofReal (B ‖z.2‖)*‖(U a).size z‖ₑ^2)
  have cb : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z :=
    (Measure.quasiMeasurePreserving_fst.ae hc).mono fun z hz => hz z.2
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
    (((hF a).p_meas.add (hV a).p_meas).mul (radialTest_meas (hU a).q_meas (hU a).potential_meas hR) |>.add
      ((hU a).p_meas.mul (radialTest_meas ((hF a).q_meas.add (hV a).q_meas)
        ((hF a).potential_meas.add (hV a).potential_meas) hR))).enorm
  have mws : (∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume) ≤
      9*ENNReal.ofReal (workConstant cMin cMax) *
        (N*ordinaryNorm τ (componentNorm fun a => (F a).kinetic) +
          L*sourceNorm τ (componentNorm fun a => (V a).kinetic)) := by
    have src := family_mixed_source_work τ h₀ hR c v cb U F V hU hF hV
    refine (lintegral_mono (fun z => Finset.sum_le_sum fun a _ => le_add_of_nonneg_left
      (show 0 ≤ ‖energyWork c v (U a) (F a+V a) z‖ₑ from bot_le))).trans ?_
    have hPk : peakNorm τ (componentNorm fun a => (U a).kinetic) ≤ N := by
      refine essSup_le_of_ae_le _ ?_
      exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t ht =>
        le_iSup (fun r : Icc 0 T => familyKineticL2 p ψ r) ⟨t,Ioc_subset_Icc_self ht⟩
    exact src.trans (mul_le_mul_right (add_le_add_left (mul_le_mul_left hPk _) _) _)
  let P (a : A) (t : ℝ) := ∫ x, radialWeight R x*(p a (t,x)*dilation (fun y => ψ a (t,y)) x)
  have endpoint (t : Icc (0:ℝ) T) : (∑ a, ‖P a t‖ₑ) ≤ 3*N^2 := by
    calc
      _ ≤ ∑ a, 3*(kineticL2 (p a) (ψ a) t)^2 := by
        apply Finset.sum_le_sum
        intro a _
        obtain ⟨hp,hpK,hψ,hψK⟩ := hEnd a t t.property
        exact radialMomentum_endpoint_of_spatial t hp hpK hψ hψK hR
      _ = 3*(familyKineticL2 p ψ t)^2 := by
        rw [familyKineticL2_sq_of_spatialSlices (fun a => (hEnd a t t.property).1)
          (fun a => (hEnd a t t.property).2.2.1),Finset.mul_sum]
      _ ≤ _ := mul_le_mul_right (pow_le_pow_left'
        (le_iSup (fun r : Icc 0 T => familyKineticL2 p ψ r) t) 2) _
  have point (a : A) : bulkMass τ R c (U a)+surfaceMass τ R c (U a) ≤
      ‖P a 0‖ₑ+‖P a T‖ₑ + ∫⁻ z, (E a z+‖W a z‖ₑ) ∂τ.prod volume := by
    refine (hMass R hR a).trans (add_le_add_right ?_ _)
    rw [lintegral_prod (fun z => E a z+‖W a z‖ₑ) ((me a).add (mw a))]
    apply lintegral_mono_ae
    filter_upwards [hc,hd] with t ht hdt
    apply lintegral_mono_ae
    have er := ae_morawetzRemainder_bound (p := fun x => p a (t,x)) (ψ := fun x => ψ a (t,x))
      hR h₀ hdt.1 hdt.2.1 hdt.2.2.1 (fun x => (ht x).1) (fun x => (ht x).2.1)
      (fun x => (hdt.2.2.2 x).1) (fun x => (hdt.2.2.2 x).2)
    filter_upwards [er,volume.ae_ne (0:Space)] with x hx hx₀
    apply add_le_add_left
    dsimp only [E]
    rw [(U a).size_enorm_square,← ENNReal.ofReal_mul (hn _ (norm_pos_iff.mpr hx₀)),
      ← ENNReal.ofReal_mul hC,← ofReal_norm,Real.norm_eq_abs]
    simpa only [C,U,Variables.radial,Variables.ofFields,Function.comp_def,mul_assoc] using ENNReal.ofReal_le_ofReal hx
  have costs : (∑ a, ∫⁻ z, (E a z+‖W a z‖ₑ) ∂τ.prod volume) =
      (∫⁻ z, ∑ a, E a z ∂τ.prod volume)+(∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume) := by
    rw [← lintegral_finsetSum' Finset.univ (f := fun a z => E a z+‖W a z‖ₑ)
      (fun a _ => (me a).add (mw a))]
    simp_rw [Finset.sum_add_distrib]
    exact lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun a _ => me a) _
  refine (Finset.sum_le_sum fun a _ => point a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib (f := fun a => ‖P a 0‖ₑ), costs]
  apply add_le_add
  · exact (add_le_add (endpoint ⟨0,le_rfl,hT⟩) (endpoint ⟨T,hT,le_rfl⟩)).trans_eq (by ring)
  · exact add_le_add meb mws

end ChaplyginBlowup.Acoustic
