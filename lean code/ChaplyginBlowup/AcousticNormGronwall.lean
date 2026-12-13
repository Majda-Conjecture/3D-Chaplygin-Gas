import ChaplyginBlowup.AcousticGronwall
import ChaplyginBlowup.DyadicSourceLocal
import ChaplyginBlowup.AcousticSources

/-! Use the time traces and both spacetime norms to absorb the small terms and apply Gronwall's inequality. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

theorem localEnergy_time_mono {τ σ : Measure ℝ} (h : τ ≤ σ) (u : SpaceTime → ℝ) :
    localEnergy τ u ≤ localEnergy σ u := by
  unfold localEnergy
  apply iSup_mono
  intro j
  exact mul_le_mul_right (eLpNorm_mono_measure _
    (Measure.restrict_mono Subset.rfl (Measure.prod_mono h (le_refl (volume : Measure Space))))) _

/-- In the a priori absorption step, all three source and local energy costs
are finite on the original slab. Only the instantaneous energy trace needs
time continuity. -/
theorem acoustic_norm_absorb_and_gronwall {T C β δ : ℝ}
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hsmall : C*δ ≤ 1/2)
    (u : ℝ → ℝ≥0∞) (S F Z : SpaceTime → ℝ)
    (hu : ContinuousOn u (Icc 0 T)) (hu_fin : ∀ t ∈ Icc 0 T, u t ≠ ⊤)
    (hS : localEnergy (volume.restrict (Icc 0 T)) S ≠ ⊤)
    (hF : ordinaryNorm (volume.restrict (Icc 0 T)) F ≠ ⊤)
    (hZ : sourceNorm (volume.restrict (Icc 0 T)) Z ≠ ⊤) :
    let τ (t : ℝ) := (volume : Measure ℝ).restrict (Icc 0 t)
    let Y (t : ℝ) := ⨆ r : Icc 0 t, u r
    let L (t : ℝ) := localEnergy (τ t) S
    let D (t : ℝ) := u 0 + (ordinaryNorm (τ t) F + sourceNorm (τ t) Z)
    (∀ t ∈ Icc 0 T, Y t+L t ≤ ENNReal.ofReal C *
      (D t+ENNReal.ofReal δ*L t+ENNReal.ofReal β*(∫⁻ r, u r ∂τ t))) →
    Y T+L T ≤ ENNReal.ofReal ((2*C)*Real.exp ((2*C)*β*T))*D T := by
  intro τ Y L D h
  have hut : ContinuousOn (fun t => (u t).toReal) (Icc 0 T) :=
    ENNReal.continuousOn_toReal.comp hu hu_fin
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hut
  have time_mono {r t : ℝ} (h : r ≤ t) : τ r ≤ τ t :=
    Measure.restrict_mono_set volume (Icc_subset_Icc_right h)
  have hY (t : ℝ) (ht : t ∈ Icc 0 T) : Y t ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply iSup_le
    intro r
    have hr : (r:ℝ) ∈ Icc 0 T := Icc_subset_Icc_right ht.2 r.property
    rw [← ENNReal.ofReal_toReal (hu_fin r hr)]
    exact ENNReal.ofReal_le_ofReal
      ((le_abs_self ((u r).toReal)).trans (by simpa only [Real.norm_eq_abs] using hM r hr))
  have hL (t : ℝ) (ht : t ∈ Icc 0 T) : L t ≠ ⊤ :=
    ne_top_of_le_ne_top hS (localEnergy_time_mono (time_mono ht.2) S)
  have hD (t : ℝ) (ht : t ∈ Icc 0 T) : D t ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hu_fin 0 (left_mem_Icc.mpr hT), ENNReal.add_ne_top.2
      ⟨ne_top_of_le_ne_top hF (lintegral_mono' (time_mono ht.2) le_rfl),
        ne_top_of_le_ne_top hZ (sourceNorm_time_mono (time_mono ht.2) Z)⟩⟩
  have hDmono : MonotoneOn (fun t => (D t).toReal) (Icc 0 T) := by
    intro r _ t ht hrt
    apply ENNReal.toReal_mono (hD t ht)
    exact add_le_add le_rfl (add_le_add (lintegral_mono' (time_mono hrt) le_rfl)
      (sourceNorm_time_mono (time_mono hrt) Z))
  have integral_eq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫⁻ r, u r ∂τ t) = ENNReal.ofReal (∫ r in (0:ℝ)..t, (u r).toReal) := by
    have hf : Integrable (fun r => (u r).toReal) (τ t) :=
      (hut.mono (Icc_subset_Icc_right ht.2)).integrableOn_compact isCompact_Icc
    rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := t))]
      with r hr
    exact (ENNReal.ofReal_toReal (hu_fin r (Icc_subset_Icc_right ht.2 hr))).symm
  have hineq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (Y t).toReal+(L t).toReal ≤ C*((D t).toReal+δ*(L t).toReal+β*(∫ r in (0:ℝ)..t, (u r).toReal)) := by
    have H := h t ht
    rw [integral_eq t ht] at H
    have hdL : D t+ENNReal.ofReal δ*L t ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hD t ht, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hL t ht)⟩
    have hInt : ENNReal.ofReal β * ENNReal.ofReal (∫ r in (0:ℝ)..t, (u r).toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have jint : 0 ≤ ∫ r in (0:ℝ)..t, (u r).toReal :=
      intervalIntegral.integral_nonneg_of_forall ht.1 (fun _ => ENNReal.toReal_nonneg)
    have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨hdL,hInt⟩)) H
    simpa only [ENNReal.toReal_add (hY t ht) (hL t ht), ENNReal.toReal_add hdL hInt,
      ENNReal.toReal_add (hD t ht) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hL t ht)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hβ,
      ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal jint] using hr
  have bound := acoustic_absorb_and_gronwall hT hC hβ hsmall hut
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun t ht => ENNReal.toReal_mono (hY t ht) (le_iSup (fun r : Icc 0 t => u r) ⟨t,right_mem_Icc.mpr ht.1⟩))
    (fun _ _ => ENNReal.toReal_nonneg) hDmono hineq
  have h_T : T ∈ Icc 0 T := right_mem_Icc.mpr hT
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hY T h_T,hL T h_T⟩)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hD T h_T))).mp
  rw [ENNReal.toReal_add (hY T h_T) (hL T h_T), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  exact bound.trans_eq (by ring)

end ChaplyginBlowup.Acoustic
