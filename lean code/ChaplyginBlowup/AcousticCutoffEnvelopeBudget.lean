import ChaplyginBlowup.AcousticWeakCutoffSourceCost
import ChaplyginBlowup.AcousticClosedSlabFluxCoefficient

/-! The original radial derivative envelope supplies the inverse-radius
coefficient bounds in the physical weak cutoff error. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

/-- For an antitone nonnegative radial envelope, its value at a positive
radius times that radius is at most the original half-line L¹ mass. -/
theorem radial_mul_envelope_le {B : ℝ → ℝ} (hm : AntitoneOn B (Ioi 0)) (hn : ∀ s > 0, 0 ≤ B s)
    (hFin : eLpNorm B 1 (volume.restrict (Ioi 0)) ≠ ⊤) {r : ℝ} (hr : 0 < r) :
    r*B r ≤ (eLpNorm B 1 (volume.restrict (Ioi 0))).toReal := by
  have hB : 0 ≤ B r := hn r hr
  have h : ENNReal.ofReal (r*B r) ≤ eLpNorm B 1 (volume.restrict (Ioi 0)) := by
    rw [ENNReal.ofReal_mul hr.le,eLpNorm_one_eq_lintegral_enorm]
    calc
      _ = ∫⁻ _ in Ioc (0:ℝ) r, ENNReal.ofReal (B r) := by
        rw [setLIntegral_const,Real.volume_Ioc,sub_zero]
        exact mul_comm _ _
      _ ≤ ∫⁻ s in Ioc (0:ℝ) r, ‖B s‖ₑ := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro s hs
        rw [Real.enorm_of_nonneg (hn s hs.1)]
        exact ENNReal.ofReal_le_ofReal (hm hs.1 hr hs.2)
      _ ≤ _ := lintegral_mono_set fun _ hs => hs.1
  exact (ENNReal.ofReal_le_iff_le_toReal hFin).mp h

set_option maxHeartbeats 2600000 in
/-- The true inverse-sound and velocity derivatives in the cutoff
correction cost a fixed coefficient constant times the radial envelope.
Only the original sound lower bound and velocity upper bound enter. -/
theorem weakCutoff_coefficients_of_radial_envelope {T a b : ℝ} (hT : 0 < T)
    (ha : 0 < a) (hb : 0 ≤ b)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)))
    (hBounds : ∀ t ∈ Icc 0 T, ∀ x, a ≤ c (t,x) ∧ ‖v (t,x)‖ ≤ b)
    (hDeriv : ∀ᵐ t ∂timeMeasure T, ∀ x : Space,
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖)
    (hm : AntitoneOn B (Ioi 0)) (hn : ∀ s > 0, 0 ≤ B s)
    (hFin : eLpNorm B 1 (volume.restrict (Ioi 0)) ≠ ⊤) :
    let η := (eLpNorm B 1 (volume.restrict (Ioi 0))).toReal
    let L := (a⁻¹+b+1+(a^2)⁻¹)*(1+η)
    0 ≤ L ∧ ∀ᵐ t ∂timeMeasure T, ∀ x : Space,
      DifferentiableAt ℝ c (t,x) ∧ c (t,x) ≠ 0 ∧ DifferentiableAt ℝ (fun y => v (t,y)) x ∧
      |(c (t,x))⁻¹| ≤ L ∧ ‖v (t,x)‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => (c (t,y))⁻¹) x‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L := by
  intro η L
  have hη : 0 ≤ η := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨hL,?_⟩
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  have hInv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hSq : 0 ≤ (a^2)⁻¹ := inv_nonneg.mpr (sq_nonneg a)
  have hL₀ : a⁻¹ + b + η + (a^2)⁻¹*η ≤ L := by
    dsimp only [L]
    nlinarith only [mul_nonneg hInv hη,mul_nonneg hb hη,hSq]
  filter_upwards [hTime,hDeriv] with t ht hD
  intro x
  let C (y : Space) := c (t,y)
  have hC := (ha.trans_le (hBounds t (Ioo_subset_Icc_self ht) x).1)
  have hCdiff : DifferentiableAt ℝ c (t,x) :=
    (hc.differentiableOn (by simp)).differentiableAt
      (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)
        (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hCd : DifferentiableAt ℝ C x :=
    (closedSlab_spatialDerivative_continuousOn hT hc).1 t (Ioo_subset_Icc_self ht)
      |>.differentiable (by simp) x
  have hVd : DifferentiableAt ℝ (fun y => v (t,y)) x :=
    (closedSlab_spatialDerivative_continuousOn hT hv).1 t (Ioo_subset_Icc_self ht)
      |>.differentiable (by simp) x
  have hinv : |(c (t,x))⁻¹| ≤ a⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hC)]
    exact (inv_le_inv₀ hC ha).mpr (hBounds t (Ioo_subset_Icc_self ht) x).1
  have hvel := (hBounds t (Ioo_subset_Icc_self ht) x).2
  refine ⟨hCdiff,hC.ne',hVd,hinv.trans (by linarith only [hL₀,hb,hη,mul_nonneg hSq hη]),
    hvel.trans (by linarith only [hL₀,hInv,hη,mul_nonneg hSq hη]),?_⟩
  by_cases hx : x = 0
  · simp [hx,hL]
  have hB := radial_mul_envelope_le hm hn hFin (norm_pos_iff.mpr hx)
  have hV := (mul_le_mul_of_nonneg_left (hD x).2 (norm_nonneg x)).trans hB
  have hDinv : ‖fderiv ℝ (fun y => (C y)⁻¹) x‖ ≤ (a^2)⁻¹*B ‖x‖ := by
    have he : fderiv ℝ (fun y => (C y)⁻¹) x = -((C x)^2)⁻¹ • fderiv ℝ C x :=
      ((hasDerivAt_inv hC.ne').comp_hasFDerivAt x hCd.hasFDerivAt).fderiv
    rw [he,norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ ((C x)^2)⁻¹)]
    exact mul_le_mul ((inv_le_inv₀ (by positivity) (by positivity)).2
      (pow_le_pow_left₀ ha.le (hBounds t (Ioo_subset_Icc_self ht) x).1 2))
      (hD x).1 (norm_nonneg _) hSq
  have hInvcost : ‖x‖*‖fderiv ℝ (fun y => (C y)⁻¹) x‖ ≤ (a^2)⁻¹*η := by
    calc
      _ ≤ ‖x‖*((a^2)⁻¹*B ‖x‖) := mul_le_mul_of_nonneg_left hDinv (norm_nonneg _)
      _ = (a^2)⁻¹*(‖x‖*B ‖x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB hSq
  exact ⟨hInvcost.trans (by linarith only [hL₀,hInv,hb,hη]),
    hV.trans (by linarith only [hL₀,hInv,hb,mul_nonneg hSq hη])⟩

end ChaplyginBlowup.Acoustic
