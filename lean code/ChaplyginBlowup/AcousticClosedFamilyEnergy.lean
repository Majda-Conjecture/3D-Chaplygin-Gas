import ChaplyginBlowup.AcousticFamilyEnergy
import ChaplyginBlowup.AcousticSpatialApproximationReadout
import ChaplyginBlowup.AcousticSourceContinuity

/-! For the finite background, add the actual energy identities at
one common observation time before bounding the array of sources. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace ContDiff

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic Helmholtz TimeSobolev

set_option maxHeartbeats 4400000 in
/-- The closed energy identities for a finite family of actual spatial
approximations give one energy bound with constants independent of the family size. -/
theorem family_closed_mixed_energy_window {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T cMin cMax : ℝ} (hT : 0 < T) (h₀ : 0 < cMin)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (hc₁ : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv₁ : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ∀ᵐ z ∂(timeMeasure T).prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z)
    (ht : ∀ᵐ z ∂(timeMeasure T).prod volume, |timePartial c z| ≤ B ‖z.2‖ ∧ ‖fderiv ℝ v z (1,0)‖ ≤ B ‖z.2‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (U F V : A → Variables ℝ)
    (hU : ∀ a, (U a).Sobolev (timeMeasure T)) (hF : ∀ a, (F a).Sobolev (timeMeasure T))
    (hV : ∀ a, (V a).Sobolev (timeMeasure T)) :
    let τ := timeMeasure T
    let L := localEnergy τ (componentNorm fun a => (U a).size)
    let k := componentNorm fun a => (U a).kinetic
    let N := ⨆ t : Icc 0 T, eLpNorm (fun x => k (t,x)) 2 volume
    let D (a : A) := coefficientEnergyWork c v (U a)
    let W (a : A) := energyWork c v (U a) (F a+V a)
    let e (a : A) (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) ((U a).q (t,x)) ((U a).p (t,x))
    (∀ a t, t ∈ Icc 0 T → (∫ r in 0..t, ∫ x, D a (r,x)+W a (r,x)) = e a t-e a 0) →
    (⨆ t : Icc 0 T, ∑ a, ENNReal.ofReal (e a t)) ≤
      (∑ a, ENNReal.ofReal (e a 0)) +
      (ENNReal.ofReal ((cMin^2)⁻¹+3*cMax^2+1) * (2*eLpNorm B 1 (volume.restrict (Ioi 0))*L^2) +
      9*ENNReal.ofReal (workConstant cMin cMax) *
        (N*ordinaryNorm τ (componentNorm fun a => (F a).kinetic) +
          L*sourceNorm τ (componentNorm fun a => (V a).kinetic))) := by
  intro τ L k N D W e hIdentity
  have md (a : A) : AEMeasurable (fun z => ‖D a z‖ₑ) (τ.prod volume) :=
    (coefficientRate_aestronglyMeasurable_closedSlab hT hc₁ hv₁ (hU a)).enorm
  have mw (a : A) : AEMeasurable (fun z => ‖W a z‖ₑ) (τ.prod volume) :=
    (energyWork_aestronglyMeasurable_closedSlab hc₁.continuousOn hv₁.continuousOn (hU a) ((hF a).add (hV a))).enorm
  have ecc := family_coefficientEnergyWork_bound τ h₀ c v U B (hc.mono fun _ hb => ⟨hb.1,hb.2.1⟩) ht hm hn
  have src := family_mixed_source_work τ h₀ zero_lt_one c v hc U F V hU hF hV
  have hPeak : peakNorm τ k ≤ N := by
    refine essSup_le_of_ae_le _ ?_
    exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun t ht =>
      le_iSup (fun s : Icc 0 T => eLpNorm (fun x => k (s,x)) 2 volume) ⟨t,Ioc_subset_Icc_self ht⟩
  have wbound : (∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume) ≤ 9*ENNReal.ofReal (workConstant cMin cMax) *
      (N*ordinaryNorm τ (componentNorm fun a => (F a).kinetic) +
        L*sourceNorm τ (componentNorm fun a => (V a).kinetic)) := by
    refine (lintegral_mono (fun z => Finset.sum_le_sum fun a _ => le_add_of_nonneg_right
      (show 0 ≤ ‖momentumWork 1 (U a) (F a+V a) z‖ₑ from bot_le))).trans ?_
    exact src.trans (mul_le_mul_right (add_le_add_left (mul_le_mul_left hPeak _) _) _)
  have hVariation (a : A) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖e a t-e a 0‖ₑ ≤ ∫⁻ z, (‖D a z‖ₑ+‖W a z‖ₑ) ∂τ.prod volume := by
    let σ := (volume : Measure ℝ).restrict (Ioc 0 t)
    have hσ : σ ≤ τ := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)
    rw [← hIdentity a t ht,intervalIntegral.integral_of_le ht.1]
    calc
      _ ≤ ∫⁻ r, ‖∫ x, (D a (r,x)+W a (r,x))‖ₑ ∂σ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ r, ∫⁻ x, (‖D a (r,x)‖ₑ+‖W a (r,x)‖ₑ) ∂volume ∂τ := by
        apply (lintegral_mono' hσ (fun _ => le_rfl)).trans
        apply lintegral_mono
        intro r
        exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (fun x => enorm_add_le _ _))
      _ = _ := (lintegral_prod (fun z => ‖D a z‖ₑ+‖W a z‖ₑ) ((md a).add (mw a))).symm
  apply iSup_le
  intro t
  have ei (a : A) : ENNReal.ofReal (e a t) ≤ ENNReal.ofReal (e a 0) + ‖e a t-e a 0‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal (by linarith only [le_abs_self (e a t-e a 0)] :
      e a t ≤ e a 0+|e a t-e a 0|)).trans ENNReal.ofReal_add_le
  refine ((Finset.sum_le_sum fun a _ => ei a).trans_eq Finset.sum_add_distrib).trans (add_le_add_right ?_ _)
  calc
    (∑ a, ‖e a t-e a 0‖ₑ) ≤ ∑ a, ∫⁻ z, (‖D a z‖ₑ+‖W a z‖ₑ) ∂τ.prod volume := by
      apply Finset.sum_le_sum
      intro a _
      exact hVariation a t t.property
    _ = ∫⁻ z, ∑ a, (‖D a z‖ₑ+‖W a z‖ₑ) ∂τ.prod volume :=
      (lintegral_finsetSum' _ (fun a _ => (md a).add (mw a))).symm
    _ = (∫⁻ z, ∑ a, ‖D a z‖ₑ ∂τ.prod volume) + ∫⁻ z, ∑ a, ‖W a z‖ₑ ∂τ.prod volume := by
      simp_rw [Finset.sum_add_distrib]
      exact lintegral_add_left' (Finset.aemeasurable_fun_sum _ fun a _ => md a) _
    _ ≤ _ := add_le_add ecc wbound

end ChaplyginBlowup.Acoustic
