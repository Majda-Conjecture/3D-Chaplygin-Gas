import ChaplyginBlowup.AcousticMassSourceSplits

/-! The principal differentiated flux uses the constant-density
projection. The lower acoustic feedback uses the physical mass
projection. Their head and tail bounds add in the same Hilbert
family norm, uniformly in the number of derivative words. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz ChaplyginBlowup.Dyadic

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

def acousticCombinedRadialConstant : ℝ := 2*(1+massEstimateConstant)

theorem acousticCombinedRadialConstant_pos : 0 < acousticCombinedRadialConstant := by
  unfold acousticCombinedRadialConstant
  linarith only [massEstimateConstant_pos]

set_option maxHeartbeats 5400000 in
theorem acoustic_combined_projected_radial_split (τ : Measure ℝ) [SFinite τ]
    {ρ : ℝ → Space → ℝ} (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hSmall : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {B : ℝ → ℝ} {k amp rate : ℝ} (hk : 0 ≤ k) (hAmp : 0 ≤ amp) (hRate : 0 ≤ rate)
    (hB : ∀ r, 0 ≤ B r) (hMono : AntitoneOn B (Ioi 0))
    (mB : Measurable (fun z : SpaceTime => B ‖z.2‖))
    (U : SpaceTime → ℝ) (S V W : A → Variables ℝ)
    (Fs Fv : A → SpaceTime → Space)
    (hS : ∀ i, (S i).Sobolev τ) (hV : ∀ i, (V i).Sobolev τ) (hW : ∀ i, (W i).Sobolev τ)
    (hs : ∀ i, IsMassSource τ (fun _ _ => 1) (Fs i) (S i))
    (hv : ∀ i, IsMassSource τ ρ (Fv i) (V i))
    (ms : ∀ i, AEStronglyMeasurable (Fs i) (τ.prod volume))
    (mv : ∀ i, AEStronglyMeasurable (Fv i) (τ.prod volume))
    (hFs : ∀ z, componentNorm Fs z ≤ amp*B ‖z.2‖*‖U z‖)
    (hFv : ∀ z, componentNorm Fv z ≤ amp*B ‖z.2‖*‖U z‖)
    (hps : ∀ z, componentNorm (fun i => (S i).p) z ≤ amp*B ‖z.2‖*‖U z‖)
    (hpv : ∀ z, componentNorm (fun i => (V i).p) z ≤ amp*B ‖z.2‖*‖U z‖)
    (hOrd : ordinaryNorm τ (familyKinetic W) ≤ ENNReal.ofReal rate*ordinaryNorm τ U) :
    ∃ P Q : A → Variables ℝ,
      (∀ i, (P i).Sobolev τ ∧ (Q i).Sobolev τ ∧ (S i+V i+W i).p = (P i).p+(Q i).p ∧
        (S i+V i+W i).potential =ᵐ[τ.prod volume] (P i).potential+(Q i).potential) ∧
      ordinaryNorm τ (familyKinetic P) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
        (ENNReal.ofReal (amp*k+rate)*ordinaryNorm τ U) ∧
      sourceNorm τ (familyKinetic Q) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
        ((2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
          localEnergy τ U) := by
  let ρ₁ : ℝ → Space → ℝ := fun _ _ => 1
  have hSmall₁ (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (ρ₁ t) x| ≤ annularDensityThreshold :=
    Eventually.of_forall fun x => by
      simpa only [ρ₁,relativeDensity,one_div_one,sub_self,abs_zero] using annularDensityThreshold_pos.le
  have h₀₁ (t : ℝ) : 0 < ρ₁ t 0 := zero_lt_one
  have hρ₁ : Measurable (Function.uncurry ρ₁) := measurable_const
  obtain ⟨P₁,Q₁,h₁,hP₁,hQ₁⟩ := mass_projected_family_radial_split τ h₀₁ hρ₁ hSmall₁
    hk hAmp hB hMono mB U S Fs hS hs ms hFs hps
  obtain ⟨P₂,Q₂,h₂,hP₂,hQ₂⟩ := mass_projected_family_radial_split τ h₀ hρ hSmall
    hk hAmp hB hMono mB U V Fv hV hv mv hFv hpv
  let A₀ : ℝ≥0∞ := 1+ENNReal.ofReal massEstimateConstant
  have hA : ENNReal.ofReal acousticCombinedRadialConstant = 2*A₀ := by
    unfold acousticCombinedRadialConstant
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_add zero_le_one massEstimateConstant_pos.le,
      ENNReal.ofReal_ofNat,ENNReal.ofReal_one]
  have hA₀ : 1 ≤ 2*A₀ := one_le_mul_of_one_le_of_one_le (by norm_num)
    (le_add_of_nonneg_right (zero_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal massEstimateConstant))
  let P (i : A) := P₁ i+P₂ i+W i
  let Q (i : A) := Q₁ i+Q₂ i
  have hP (i : A) : (P₁ i+P₂ i).Sobolev τ := (h₁ i).1.add (h₂ i).1
  refine ⟨P,Q,?_,?_,?_⟩
  · intro i
    obtain ⟨_,hQ₁ᵢ,hp₁,hq₁⟩ := h₁ i
    obtain ⟨_,hQ₂ᵢ,hp₂,hq₂⟩ := h₂ i
    refine ⟨(hP i).add (hW i),hQ₁ᵢ.add hQ₂ᵢ,?_,?_⟩
    · change (S i).p+(V i).p+(W i).p =
        ((P₁ i).p+(P₂ i).p+(W i).p)+((Q₁ i).p+(Q₂ i).p)
      rw [hp₁,hp₂]
      abel
    · change (S i).potential+(V i).potential+(W i).potential =ᵐ[τ.prod volume]
        ((P₁ i).potential+(P₂ i).potential+(W i).potential)+((Q₁ i).potential+(Q₂ i).potential)
      filter_upwards [hq₁,hq₂] with z hz₁ hz₂
      simp only [Pi.add_apply] at hz₁ hz₂ ⊢
      rw [hz₁,hz₂]
      abel
  · have hP₁₂ := ordinary_familyKinetic_add_le P₁ P₂
      (componentNorm_meas fun i => (h₁ i).1.kinetic_meas)
      (componentNorm_meas fun i => (h₂ i).1.kinetic_meas)
    have hP' := ordinary_familyKinetic_add_le (fun i => P₁ i+P₂ i) W
      (componentNorm_meas fun i => (hP i).kinetic_meas) (componentNorm_meas fun i => (hW i).kinetic_meas)
    let a := ENNReal.ofReal (amp*k)*ordinaryNorm τ U
    let b := ENNReal.ofReal rate*ordinaryNorm τ U
    calc
      _ ≤ _ := hP'
      _ ≤ (A₀*a+A₀*a)+b := add_le_add (hP₁₂.trans (add_le_add hP₁ hP₂)) hOrd
      _ = 2*A₀*a+1*b := by ring
      _ ≤ 2*A₀*a+(2*A₀)*b := add_le_add le_rfl (mul_le_mul' hA₀ (le_refl b))
      _ = _ := by rw [hA,ENNReal.ofReal_add (mul_nonneg hAmp hk) hRate]; dsimp only [a,b]; ring
  · have hQ' := weighted_familyKinetic_add_le Q₁ Q₂
      (componentNorm_meas fun i => (h₁ i).2.1.kinetic_meas)
      (componentNorm_meas fun i => (h₂ i).2.1.kinetic_meas)
    refine hQ'.trans ((add_le_add hQ₁ hQ₂).trans_eq ?_)
    rw [hA]
    dsimp only [A₀]
    ring

end ChaplyginBlowup.Acoustic
