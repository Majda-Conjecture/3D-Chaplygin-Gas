import ChaplyginBlowup.AcousticCountedNorm
import ChaplyginBlowup.AcousticSourceWork

/-! Apply the Cauchy–Schwarz inequality to the pointwise sum over components in the energy and momentum pairings with the forcing. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A ι : Type*} [Fintype A]

private def sourceWorkNorm (R : ℝ) (c : ι × Space → ℝ) (v : ι × Space → Space)
    (U F : Variables ι) (z : ι × Space) : ℝ≥0∞ :=
  ‖energyWork c v U F z‖ₑ + ‖momentumWork R U F z‖ₑ

private theorem sourceWorkNorm_add_le (R : ℝ) (c : ι × Space → ℝ) (v : ι × Space → Space)
    (U F H : Variables ι) (z : ι × Space) :
    sourceWorkNorm R c v U (F+H) z ≤ sourceWorkNorm R c v U F z + sourceWorkNorm R c v U H z := by
  have hE : energyWork c v U (F+H) z = energyWork c v U F z + energyWork c v U H z := by
    change ⟪_,F.q z+H.q z⟫ + _*(F.p z+H.p z) = _
    rw [inner_add_right, mul_add]
    unfold energyWork
    ring
  have hM : momentumWork R U (F+H) z = momentumWork R U F z + momentumWork R U H z := by
    unfold momentumWork
    have ht : (F+H).radialTest R z = F.radialTest R z + H.radialTest R z := by
      change ⟪_,F.q z+H.q z⟫ + _*(F.potential z+H.potential z) = _
      rw [inner_add_right, mul_add]
      unfold Variables.radialTest
      ring
    rw [ht]
    change (F.p z+H.p z)*_ + _*(F.radialTest R z+H.radialTest R z) = _
    ring
  rw [sourceWorkNorm, hE, hM]
  exact (add_le_add (enorm_add_le _ _) (enorm_add_le _ _)).trans_eq (by simp only [sourceWorkNorm]; ac_rfl)

private theorem family_sourceWorkNorm_le {cMin cMax R : ℝ} (h₀ : 0 < cMin) (hR : 0 < R)
    (c : ι × Space → ℝ) (v : ι × Space → Space) (U F : A → Variables ι)
    {z : ι × Space} (hx : z.2 ≠ 0) (hc : cMin ≤ c z) (h₁ : c z ≤ cMax) (hv : ‖v z‖ ≤ c z) :
    (∑ a, sourceWorkNorm R c v (U a) (F a) z) ≤ ENNReal.ofReal (workConstant cMin cMax) *
      (‖componentNorm (fun a => (U a).size) z‖ₑ * ‖componentNorm (fun a => (F a).size) z‖ₑ) := by
  let K := workConstant cMin cMax
  let u (a : A) := (U a).size z
  let f (a : A) := (F a).size z
  let un := componentNorm (fun a => (U a).size) z
  let fn := componentNorm (fun a => (F a).size) z
  have hMax := h₀.trans_le (hc.trans h₁)
  have hK : 0 ≤ K := by dsimp only [K,workConstant]; positivity
  have hu (a : A) : 0 ≤ u a := Real.sqrt_nonneg _
  have hf (a : A) : 0 ≤ f a := Real.sqrt_nonneg _
  have cs : ∑ a, u a * f a ≤ un * fn := by
    simpa only [un,fn,u,f,componentNorm,Real.norm_eq_abs,sq_abs] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ u f
  calc
    _ ≤ ∑ a, ENNReal.ofReal (K * (u a * f a)) := by
      apply Finset.sum_le_sum
      intro a _
      have h := ENNReal.ofReal_le_ofReal (work_bound h₀ hR c v (U a) (F a) hx hc h₁ hv)
      rw [ENNReal.ofReal_add (abs_nonneg (energyWork c v (U a) (F a) z))
        (abs_nonneg (momentumWork R (U a) (F a) z))] at h
      simpa only [sourceWorkNorm, ← Real.norm_eq_abs, ofReal_norm] using h
    _ = ENNReal.ofReal (K * ∑ a, u a * f a) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      exact fun a _ => mul_nonneg hK (mul_nonneg (hu a) (hf a))
    _ ≤ ENNReal.ofReal (K * (un * fn)) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left cs hK)
    _ = _ := by
      rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_mul (show 0 ≤ un from Real.sqrt_nonneg _),
        ← Real.enorm_of_nonneg (show 0 ≤ un from Real.sqrt_nonneg _),
        ← Real.enorm_of_nonneg (show 0 ≤ fn from Real.sqrt_nonneg _)]

/-- Uniform in the number of equations. The ordinary and annular terms use the
kinetic parts of the source families, as in the one-equation estimate. -/
theorem family_mixed_source_work [MeasurableSpace ι] (τ : Measure ι) [SFinite τ]
    {cMin cMax R : ℝ} (h₀ : 0 < cMin) (hR : 0 < R) (c : ι × Space → ℝ) (v : ι × Space → Space)
    (hc : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z)
    (U F H : A → Variables ι) (hu : ∀ a, (U a).Sobolev τ)
    (hf : ∀ a, (F a).Sobolev τ) (hh : ∀ a, (H a).Sobolev τ)
    [MeasurableSpace A] [MeasurableSingletonClass A] :
    (∫⁻ z, ∑ a, (‖energyWork c v (U a) (F a+H a) z‖ₑ +
      ‖momentumWork R (U a) (F a+H a) z‖ₑ) ∂τ.prod volume) ≤
      9 * ENNReal.ofReal (workConstant cMin cMax) *
        (peakNorm τ (componentNorm fun a => (U a).kinetic) *
          ordinaryNorm τ (componentNorm fun a => (F a).kinetic) +
          localEnergy τ (componentNorm fun a => (U a).size) *
            sourceNorm τ (componentNorm fun a => (H a).kinetic)) := by
  let K := ENNReal.ofReal (workConstant cMin cMax)
  let u := componentNorm fun a => (U a).size
  let f := componentNorm fun a => (F a).size
  let h := componentNorm fun a => (H a).size
  have mu : AEStronglyMeasurable u (τ.prod volume) := componentNorm_meas fun a => (hu a).size_meas
  have mf : AEStronglyMeasurable f (τ.prod volume) := componentNorm_meas fun a => (hf a).size_meas
  have mh : AEStronglyMeasurable h (τ.prod volume) := componentNorm_meas fun a => (hh a).size_meas
  have ho := ordinary_pairing τ mu mf
  have hw : (∫⁻ z, ‖u z‖ₑ * ‖h z‖ₑ ∂τ.prod volume) ≤ localEnergy τ u * sourceNorm τ h := by
    simpa only [Real.inner_apply,enorm_mul,mul_comm] using absolute_pairing_bound τ mu mh
  calc
    _ ≤ ∫⁻ z, K*(‖u z‖ₑ*‖f z‖ₑ+‖u z‖ₑ*‖h z‖ₑ) ∂τ.prod volume := by
      apply lintegral_mono_ae
      filter_upwards [hc, Measure.quasiMeasurePreserving_snd.ae (volume.ae_ne (0:Space))] with z hz hx
      change (∑ a, sourceWorkNorm R c v (U a) (F a+H a) z) ≤ _
      calc
        _ ≤ ∑ a, (sourceWorkNorm R c v (U a) (F a) z+sourceWorkNorm R c v (U a) (H a) z) :=
          Finset.sum_le_sum fun a _ => sourceWorkNorm_add_le R c v (U a) (F a) (H a) z
        _ ≤ _ := by
          rw [Finset.sum_add_distrib, mul_add]
          exact add_le_add
            (family_sourceWorkNorm_le h₀ hR c v U F hx hz.1 hz.2.1 hz.2.2)
            (family_sourceWorkNorm_le h₀ hR c v U H hx hz.1 hz.2.1 hz.2.2)
    _ = K*((∫⁻ z, ‖u z‖ₑ*‖f z‖ₑ ∂τ.prod volume) + ∫⁻ z, ‖u z‖ₑ*‖h z‖ₑ ∂τ.prod volume) := by
      rw [lintegral_const_mul' K _ ENNReal.ofReal_ne_top,
        lintegral_add_left' (f := fun z => ‖u z‖ₑ*‖f z‖ₑ) (mu.enorm.mul mf.enorm)]
    _ ≤ K*((3*peakNorm τ (componentNorm fun a => (U a).kinetic)) *
            (3*ordinaryNorm τ (componentNorm fun a => (F a).kinetic)) +
              localEnergy τ u * (9*sourceNorm τ (componentNorm fun a => (H a).kinetic))) :=
      mul_le_mul_right (add_le_add
        (ho.trans (mul_le_mul' (Variables.Sobolev.family_peak_bound hu) (Variables.Sobolev.family_ordinary_bound hf)))
        (hw.trans (mul_le_mul_right (Variables.Sobolev.family_weighted_bound hh) _))) _
    _ = _ := by change _ = 9*K*_; ring

end ChaplyginBlowup.Acoustic
