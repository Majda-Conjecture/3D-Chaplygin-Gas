import ChaplyginBlowup.AcousticSmoothNorms
import ChaplyginBlowup.MorawetzPositive
import ChaplyginBlowup.TimeSobolevSpace

/-! Bound the actual positive radial costs using the original coefficient
envelope and the two sources of the same finite-time spatial approximation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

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

set_option maxHeartbeats 3500000 in
/-- The exact closed radial inequality for a single spatial approximation
gives the manuscript radial budget on the original slab. The endpoint
cost needs only the smooth compact spatial slices there. -/
theorem acoustic_positive_costs_of_mixed_sources {T R cMin cMax : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (h₀ : 0 < cMin)
    {p ψ c : SpaceTime → ℝ} {v : SpaceTime → Space} (F W : Variables ℝ)
    (hU : (Variables.ofFields p ψ).Sobolev (timeMeasure T))
    (hF : F.Sobolev (timeMeasure T)) (hW : W.Sobolev (timeMeasure T))
    (hEnd : ∀ t ∈ Icc 0 T,
      Continuous (fun x => p (t,x)) ∧ HasCompactSupport (fun x => p (t,x)) ∧
      ContDiff ℝ ∞ (fun x => ψ (t,x)) ∧ HasCompactSupport (fun x => ψ (t,x)))
    {B : ℝ → ℝ}
    (hC : ∀ᵐ t ∂timeMeasure T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x))
    (hD : ∀ᵐ t ∂timeMeasure T,
      Differentiable ℝ (fun x => c (t,x)) ∧ Differentiable ℝ (fun x => v (t,x)) ∧
      (∀ x, v (t,-x) = -v (t,x)) ∧ ∀ x : Space,
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    let τ := timeMeasure T
    let U := Variables.ofFields p ψ
    let M (t : ℝ) := ∫ x, radialWeight R x*(p (t,x)*dilation (fun y => ψ (t,y)) x)
    let A (z : SpaceTime) := momentumWork R U (F+W) z
    let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x))
        (fun x => ψ (z.1,x)) (fun x => v (z.1,x)) z.2
    let L := localEnergy τ U.size
    let N := ⨆ t : Icc 0 T, kineticL2 p ψ t
    bulkMass τ R c U + surfaceMass τ R c U ≤
      ‖M 0‖ₑ+‖M T‖ₑ+(∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖A (t,x)‖ₑ) ∂volume ∂τ) →
    bulkMass τ R c U + surfaceMass τ R c U ≤ 6*N^2 +
      (ENNReal.ofReal (3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1) *
        (2*eLpNorm B 1 (volume.restrict (Ioi 0))*L^2) +
        9*ENNReal.ofReal (workConstant cMin cMax) *
          (N*ordinaryNorm τ F.kinetic+L*sourceNorm τ W.kinetic)) := by
  intro τ U M A r L N hMass
  let C := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  let D (z : SpaceTime) := ENNReal.ofReal C*(ENNReal.ofReal (B ‖z.2‖)*‖U.size z‖ₑ^2)
  have hDm : AEMeasurable D (τ.prod volume) :=
    aemeasurable_const.mul (((radial_envelope_meas hm).comp measurable_snd |>.ennreal_ofReal.aemeasurable).mul
      (hU.size_meas.enorm.pow_const 2))
  have hAm : AEMeasurable (fun z => ‖A z‖ₑ) (τ.prod volume) :=
    (((hF.p_meas.add hW.p_meas).mul (radialTest_meas hU.q_meas hU.potential_meas hR)).add
      (hU.p_meas.mul (radialTest_meas (hF.q_meas.add hW.q_meas) (hF.potential_meas.add hW.potential_meas) hR))).enorm
  have hJoint : (∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖A (t,x)‖ₑ) ∂volume ∂τ) ≤
      (∫⁻ z, D z ∂τ.prod volume)+(∫⁻ z, ‖A z‖ₑ ∂τ.prod volume) := by
    calc
      _ ≤ ∫⁻ t, ∫⁻ x, (D (t,x)+‖A (t,x)‖ₑ) ∂volume ∂τ := by
        apply lintegral_mono_ae
        filter_upwards [hC,hD] with t ht hd
        apply lintegral_mono_ae
        have h := ae_morawetzRemainder_bound (p := fun x => p (t,x)) (ψ := fun x => ψ (t,x))
          hR h₀ hd.1 hd.2.1 hd.2.2.1 (fun x => (ht x).1) (fun x => (ht x).2.1)
          (fun x => (hd.2.2.2 x).1) (fun x => (hd.2.2.2 x).2)
        filter_upwards [h,volume.ae_ne (0:Space)] with x hx hx₀
        apply add_le_add_left
        change ‖r (t,x)‖ₑ ≤ ENNReal.ofReal C*(ENNReal.ofReal (B ‖x‖)*‖U.size (t,x)‖ₑ^2)
        rw [U.size_enorm_square,← ENNReal.ofReal_mul (hn _ (norm_pos_iff.mpr hx₀)),
          ← ENNReal.ofReal_mul (by dsimp [C]; positivity : 0 ≤ C),← ofReal_norm,Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hx.trans_eq (mul_assoc _ _ _))
      _ = ∫⁻ z, (D z+‖A z‖ₑ) ∂τ.prod volume :=
        (lintegral_prod (fun z => D z+‖A z‖ₑ) (hDm.add hAm)).symm
      _ = _ := lintegral_add_left' hDm _
  have hCoef : (∫⁻ z, D z ∂τ.prod volume) ≤ ENNReal.ofReal C *
      (2*eLpNorm B 1 (volume.restrict (Ioi 0))*L^2) := by
    dsimp only [D,L]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (quadratic_envelope τ U.size hm hn) _
  have hPk : peakNorm τ U.kinetic ≤ N := by
    refine essSup_le_of_ae_le _ ?_
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t ht =>
      le_iSup (fun s : Icc 0 T => kineticL2 p ψ s) ⟨t,Ioc_subset_Icc_self ht⟩
  have hC' : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z :=
    (Measure.quasiMeasurePreserving_fst.ae hC).mono fun z hz => hz z.2
  have hWork := mixed_source_work τ h₀ hR c v hC' U F W hU hF hW
  have hWcost : (∫⁻ z, ‖A z‖ₑ ∂τ.prod volume) ≤ 9*ENNReal.ofReal (workConstant cMin cMax) *
      (N*ordinaryNorm τ F.kinetic+L*sourceNorm τ W.kinetic) := by
    refine (lintegral_mono (fun z => le_add_of_nonneg_left
      (show 0 ≤ ‖energyWork c v U (F+W) z‖ₑ from bot_le))).trans (hWork.trans ?_)
    exact mul_le_mul_right (add_le_add_left (mul_le_mul_left hPk _) _) _
  have hE (t : Icc (0:ℝ) T) : ‖M t‖ₑ ≤ 3*N^2 := by
    obtain ⟨hp,hpK,hψ,hψK⟩ := hEnd t t.property
    exact (radialMomentum_endpoint_of_spatial t hp hpK hψ hψK hR).trans
      (mul_le_mul_right (pow_le_pow_left' (le_iSup (fun s : Icc 0 T => kineticL2 p ψ s) t) 2) _)
  have hSum : ‖M 0‖ₑ+‖M T‖ₑ ≤ 6*N^2 := by
    have hb := add_le_add (hE ⟨0,le_rfl,hT⟩) (hE ⟨T,hT,le_rfl⟩)
    exact hb.trans_eq (by ring)
  exact hMass.trans (add_le_add hSum (hJoint.trans (add_le_add hCoef hWcost)))

end ChaplyginBlowup.Acoustic
