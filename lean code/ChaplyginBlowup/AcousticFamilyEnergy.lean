import ChaplyginBlowup.AcousticFamilySourceWork
import ChaplyginBlowup.AcousticEnergyIncrement

/-! Sum the higher-order acoustic energy identities at common endpoints before taking the supremum in time. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A : Type*} [Fintype A]

theorem componentNorm_enorm_sq {X E : Type*} [NormedAddCommGroup E] (u : A → X → E) (x : X) :
    ‖componentNorm u x‖ₑ^2 = ∑ a, ‖u a x‖ₑ^2 := by
  have hp : 0 ≤ ∑ a, ‖u a x‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.enorm_of_nonneg (componentNorm_nonneg u x), ← ENNReal.ofReal_pow (componentNorm_nonneg u x) 2,
    componentNorm, Real.sq_sqrt hp, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact Finset.sum_congr rfl fun a _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

def coefficientEnergyWork (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : Variables ℝ) (z : SpaceTime) :
    ℝ := coefficientRate (c z) (timePartial c z) (fderiv ℝ v z (1,0)) (U.q z) (U.p z)

theorem family_coefficientEnergyWork_bound (τ : Measure ℝ) {cMin cMax : ℝ} (h₀ : 0 < cMin)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space) (U : A → Variables ℝ) (B : ℝ → ℝ)
    (hc : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax)
    (ht : ∀ᵐ z ∂τ.prod volume, |timePartial c z| ≤ B ‖z.2‖ ∧ ‖fderiv ℝ v z (1,0)‖ ≤ B ‖z.2‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r) :
    (∫⁻ z, ∑ a, ‖coefficientEnergyWork c v (U a) z‖ₑ ∂τ.prod volume) ≤
      ENNReal.ofReal ((cMin^2)⁻¹+3*cMax^2+1) * (2*eLpNorm B 1 (volume.restrict (Ioi 0)) *
        (localEnergy τ (componentNorm fun a => (U a).size))^2) := by
  let C := (cMin^2)⁻¹+3*cMax^2+1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal C * (ENNReal.ofReal (B ‖z.2‖) *
          ‖componentNorm (fun a => (U a).size) z‖ₑ^2) ∂τ.prod volume := by
      apply lintegral_mono_ae
      filter_upwards [hc, ht] with z hz hb
      rw [componentNorm_enorm_sq, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      have hB := (abs_nonneg _).trans hb.1
      let V := U a
      have h := coefficientRate_bound (V.p z) h₀ hz.1 hz.2 hb.1 hb.2 (q := V.q z)
      have he : |coefficientEnergyWork c v V z| ≤ C*(B ‖z.2‖*((V.p z)^2+‖V.q z‖^2+(V.radial z)^2)) :=
        h.trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (mul_nonneg hC hB))
      change ‖coefficientEnergyWork c v V z‖ₑ ≤ ENNReal.ofReal C *
        (ENNReal.ofReal (B ‖z.2‖)*‖V.size z‖ₑ^2)
      rw [V.size_enorm_square, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul hC,
        ← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal he
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (quadratic_envelope τ _ hm hn) _

private theorem coefficientEnergyWork_meas {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}
    (h : CompactAcousticOn I c p ψ f G v) (τ : Measure ℝ) :
    AEStronglyMeasurable (coefficientEnergyWork c v (Variables.ofFields p ψ)) (τ.prod volume) := by
  have hQ (z : SpaceTime) : (Variables.ofFields p ψ).q z = spatialGradient ψ z :=
    (spatialGradient_slice (h.potential.differentiable (by simp) z)).symm
  have hdv : Continuous (fun z : SpaceTime => fderiv ℝ v z (1,0)) :=
    ((h.velocity.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hc := h.sound.continuous
  have dc := (smooth_timePartial h.sound).continuous
  have dq := (smooth_spatialGradient h.potential).continuous
  have hp := h.pressure.continuous
  unfold coefficientEnergyWork coefficientRate
  simp_rw [hQ]
  apply Continuous.aestronglyMeasurable
  exact continuous_const.mul (((((dc.div (hc.pow 2) (fun z => pow_ne_zero _ (h.nonzero z))).neg).mul
    (dq.norm.pow 2)).add (((continuous_const.mul (hc.pow 2)).mul dc).mul (hp.pow 2))).sub
    ((continuous_const.mul hp).mul (hdv.inner dq)))

private theorem energyWork_meas {τ : Measure ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (mc : Measurable c) (mv : AEStronglyMeasurable v (τ.prod volume))
    {U F H : Variables ℝ} (hu : U.Sobolev τ) (hf : F.Sobolev τ) (hh : H.Sobolev τ) :
    AEStronglyMeasurable (energyWork c v U (F+H)) (τ.prod volume) := by
  have mV : AEStronglyMeasurable (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z))
      (τ.prod volume) := (mc.inv.aestronglyMeasurable.smul hu.q_meas).sub (hu.p_meas.smul mv)
  have mS : AEStronglyMeasurable (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z))
      (τ.prod volume) := (((mc.pow_const 3).aestronglyMeasurable).mul hu.p_meas).sub (mv.inner hu.q_meas)
  exact (mV.inner (hf.q_meas.add hh.q_meas)).add (mS.mul (hf.p_meas.add hh.p_meas))

theorem CompactAcousticOn.sobolev_fields {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}
    (h : CompactAcousticOn I c p ψ f G v) (τ : Measure ℝ) : (Variables.ofFields p ψ).Sobolev τ := by
  obtain ⟨K,hK,hS⟩ := h.support
  exact Variables.sobolev_ofFields τ h.pressure.continuous.aestronglyMeasurable h.potential
    (Eventually.of_forall fun t => hK.of_isClosed_subset (isClosed_tsupport _) fun _ hx => hS t (.inr hx))

theorem CompactAcousticOn.energy_variation_integral {s t : ℝ} {I : Set ℝ}
    {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space}
    (h : CompactAcousticOn I c p ψ (f+g) (G+H) v) (hst : s ≤ t) (hsub : Icc s t ⊆ I)
    (hf : ∀ r ∈ Icc s t, Differentiable ℝ (fun x => f (r,x)))
    (hg : ∀ r ∈ Icc s t, Differentiable ℝ (fun x => g (r,x)))
    (hF : (Variables.ofFields G f).Sobolev (volume.restrict (Icc s t)))
    (hH : (Variables.ofFields H g).Sobolev (volume.restrict (Icc s t))) :
    let τ := volume.restrict (Icc s t)
    let U := Variables.ofFields p ψ
    ‖totalEnergy c p ψ v t-totalEnergy c p ψ v s‖ₑ ≤ ∫⁻ z,
      (‖coefficientEnergyWork c v U z‖ₑ + ‖energyWork c v U
        (Variables.ofFields G f + Variables.ofFields H g) z‖ₑ) ∂τ.prod volume := by
  intro τ U
  let D := coefficientEnergyWork c v U
  let W := energyWork c v U (Variables.ofFields G f + Variables.ofFields H g)
  have md := coefficientEnergyWork_meas h τ
  have mw := energyWork_meas h.sound.continuous.measurable h.velocity.continuous.aestronglyMeasurable
    (h.sobolev_fields τ) hF hH
  have rate : energyRateOn c p ψ (f+g) (G+H) v =ᵐ[τ] fun r => ∫ x, D (r,x)+W (r,x) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := s) (b := t))] with r hr
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only [D,W,coefficientEnergyWork,energyWork,Variables.ofFields,Pi.add_apply]
    change _ = coefficientRate _ _ _ (gradient (fun y => ψ (r,y)) x) _ +
      (⟪vectorFlux _ _ (gradient (fun y => ψ (r,y)) x) _, gradient (fun y => f (r,y)) x+
        gradient (fun y => g (r,y)) x⟫ + scalarFlux _ _ (gradient (fun y => ψ (r,y)) x) _*(G (r,x)+H (r,x)))
    rw [spatialGradient_slice (h.potential.differentiable (by simp) (r,x)),gradient_sum (hf r hr) (hg r hr)]
    rw [show U.p (r,x) = p (r,x) from rfl]
    ring
  rw [← (h.slab_balances hst hsub zero_lt_one).2.1, integral_congr_ae rate]
  calc
    _ ≤ ∫⁻ r, ‖∫ x, (D (r,x)+W (r,x))‖ₑ ∂τ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ r, ∫⁻ x, (‖D (r,x)‖ₑ+‖W (r,x)‖ₑ) ∂volume ∂τ := by
      apply lintegral_mono
      intro r
      exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => enorm_add_le _ _)
    _ = _ := (lintegral_prod _ (md.enorm.add mw.enorm)).symm

theorem family_energy_window [MeasurableSpace A] [MeasurableSingletonClass A]
    {s T cMin cMax : ℝ} (h₀ : 0 < cMin) {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {p ψ f g G H : A → SpaceTime → ℝ} {B : ℝ → ℝ}
    (h : ∀ a, CompactAcousticOn (Icc s T) c (p a) (ψ a) (f a+g a) (G a+H a) v)
    (hc : ∀ t ∈ Icc s T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x))
    (ht : ∀ t ∈ Icc s T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hf : ∀ a t, t ∈ Icc s T → Differentiable ℝ (fun x => f a (t,x)))
    (hg : ∀ a t, t ∈ Icc s T → Differentiable ℝ (fun x => g a (t,x)))
    (hF : ∀ a, (Variables.ofFields (G a) (f a)).Sobolev (volume.restrict (Icc s T)))
    (hH : ∀ a, (Variables.ofFields (H a) (g a)).Sobolev (volume.restrict (Icc s T))) :
    let τ := volume.restrict (Icc s T)
    let U (a : A) := Variables.ofFields (p a) (ψ a)
    let L := localEnergy τ (componentNorm fun a => (U a).size)
    let k := componentNorm fun a => (U a).kinetic
    let N := ⨆ t : Icc s T, eLpNorm (fun x => k (t,x)) 2 volume
    (⨆ t : Icc s T, ∑ a, ENNReal.ofReal (totalEnergy c (p a) (ψ a) v t)) ≤
      (∑ a, ENNReal.ofReal (totalEnergy c (p a) (ψ a) v s)) +
      (ENNReal.ofReal ((cMin^2)⁻¹+3*cMax^2+1) * (2*eLpNorm B 1 (volume.restrict (Ioi 0))*L^2) +
      9*ENNReal.ofReal (workConstant cMin cMax) *
        (N*ordinaryNorm τ (componentNorm fun a => (Variables.ofFields (G a) (f a)).kinetic) +
          L*sourceNorm τ (componentNorm fun a => (Variables.ofFields (H a) (g a)).kinetic))) := by
  intro τ U L k N
  let F (a : A) := Variables.ofFields (G a) (f a)
  let V (a : A) := Variables.ofFields (H a) (g a)
  let D (a : A) := coefficientEnergyWork c v (U a)
  let W (a : A) := energyWork c v (U a) (F a+V a)
  let e (a : A) := totalEnergy c (p a) (ψ a) v
  have tm : ∀ᵐ z : SpaceTime ∂τ.prod volume, z.1 ∈ Icc s T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Icc)
  have cb := tm.mono fun z hz => hc z.1 hz z.2
  have tb := tm.mono fun z hz => ht z.1 hz z.2
  have hU (a : A) := (h a).sobolev_fields τ
  have md (a : A) : AEMeasurable (fun z => ‖D a z‖ₑ) (τ.prod volume) :=
    (coefficientEnergyWork_meas (h a) τ).enorm
  have mw (a : A) : AEMeasurable (fun z => ‖W a z‖ₑ) (τ.prod volume) :=
    (energyWork_meas (h a).sound.continuous.measurable (h a).velocity.continuous.aestronglyMeasurable
      (hU a) (hF a) (hH a)).enorm
  have ecc := family_coefficientEnergyWork_bound τ h₀ c v U B (cb.mono fun _ h => ⟨h.1,h.2.1⟩) tb hm hn
  have src := family_mixed_source_work τ h₀ zero_lt_one c v cb U F V hU hF hH
  have wbound : (∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume) ≤ 9*ENNReal.ofReal (workConstant cMin cMax) *
      (N*ordinaryNorm τ (componentNorm fun a => (F a).kinetic) +
        L*sourceNorm τ (componentNorm fun a => (V a).kinetic)) := by
    refine (lintegral_mono (fun z => Finset.sum_le_sum fun a _ => le_add_of_nonneg_right
      (show 0 ≤ ‖momentumWork 1 (U a) (F a+V a) z‖ₑ from bot_le))).trans ?_
    exact src.trans (mul_le_mul_right (add_le_add_left (mul_le_mul_left (peakNorm_le_window s T k) _) _) _)
  apply iSup_le
  intro t
  let σ := volume.restrict (Icc s (t:ℝ))
  have hsub : Icc s (t:ℝ) ⊆ Icc s T := fun _ hs => ⟨hs.1,hs.2.trans t.property.2⟩
  have hle : σ ≤ τ := Measure.restrict_mono_set volume hsub
  have hprod := Measure.prod_mono hle (le_refl (volume : Measure Space))
  have restrict_fields {Z : Variables ℝ} (hz : Z.Sobolev τ) : Z.Sobolev σ :=
    ⟨hz.p_meas.mono_measure hprod, hz.q_meas.mono_measure hprod, hz.potential_meas.mono_measure hprod,
      ae_mono hle hz.slices⟩
  have ei (a : A) : ENNReal.ofReal (e a t) ≤ ENNReal.ofReal (e a s) + ‖e a t-e a s‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (e a t-e a s)] :
      e a t ≤ e a s+|e a t-e a s|)).trans ENNReal.ofReal_add_le
  refine ((Finset.sum_le_sum fun a _ => ei a).trans_eq Finset.sum_add_distrib).trans (add_le_add_right ?_ _)
  calc
    (∑ a, ‖e a t-e a s‖ₑ) ≤ ∑ a, ∫⁻ z, (‖D a z‖ₑ+‖W a z‖ₑ) ∂τ.prod volume := by
      apply Finset.sum_le_sum
      intro a _
      exact ((h a).energy_variation_integral t.property.1 hsub (fun r hr => hf a r (hsub hr))
        (fun r hr => hg a r (hsub hr)) (restrict_fields (hF a)) (restrict_fields (hH a))).trans
        (lintegral_mono' hprod (fun _ => le_rfl))
    _ = ∫⁻ z, ∑ a, (‖D a z‖ₑ+‖W a z‖ₑ) ∂τ.prod volume :=
      (lintegral_finsetSum' _ (fun a _ => (md a).add (mw a))).symm
    _ = (∫⁻ z, ∑ a, ‖D a z‖ₑ ∂τ.prod volume) + ∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume := by
      simp_rw [Finset.sum_add_distrib]
      exact lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun a _ => md a) _
    _ ≤ _ := add_le_add ecc wbound

end ChaplyginBlowup.Acoustic
