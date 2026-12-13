import ChaplyginBlowup.EnvelopeMultipliers
import ChaplyginBlowup.MassWeightedEstimate

/-! Before taking potentials, split the source terms of the same order using the truncated radial envelope and the positive part of its excess above the threshold. -/
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem positivePart_le_fourth_div_cube {s k : ℝ} (hk : 0 < k) :
    max (s-k) 0 ≤ s^4/k^3 := by
  apply max_le _ (by positivity)
  by_cases hsk : s ≤ k
  · exact (sub_nonpos.mpr hsk).trans (by positivity)
  · have hs : 0 < s := hk.trans (lt_of_not_ge hsk)
    have hcube : k^3 ≤ s^3 := pow_le_pow_left₀ hk.le (le_of_not_ge hsk) _
    refine (sub_le_self s hk.le).trans ((le_div_iff₀ (by positivity)).mpr ?_)
    calc
      _ ≤ s*s^3 := mul_le_mul_of_nonneg_left hcube hs.le
      _ = _ := by ring

private theorem fourth_moment {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : X → ℝ) :
    (eLpNorm B 4 μ)^4 = ∫⁻ r, ‖B r‖ₑ^(4:ℕ) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have hp (r : X) : ‖B r‖ₑ^(4:ℝ) = ‖B r‖ₑ^(4:ℕ) := ENNReal.rpow_natCast _ 4
  simp only [ENNReal.toReal_ofNat,one_div,hp]
  simpa only [Nat.cast_ofNat] using
    ENNReal.rpow_inv_natCast_pow (n := 4) (by decide) (∫⁻ r, ‖B r‖ₑ^(4:ℕ) ∂μ)

theorem positivePart_l1_le_fourth_moment {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → ℝ) {k : ℝ} (hk : 0 < k) :
    eLpNorm (fun r => max (B r-k) 0) 1 μ ≤ ENNReal.ofReal (k^3)⁻¹ * (eLpNorm B 4 μ)^4 := by
  have hkn : ENNReal.ofReal (k^3)⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_one_eq_lintegral_enorm, fourth_moment μ, ← lintegral_const_mul' _ _ hkn]
  apply lintegral_mono
  intro r
  change ‖max (B r-k) 0‖ₑ ≤ ENNReal.ofReal (k^3)⁻¹ * ‖B r‖ₑ^(4:ℕ)
  rw [Real.enorm_of_nonneg (le_max_right ..), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hk.le _)), Real.norm_eq_abs]
  apply ENNReal.ofReal_le_ofReal
  have he : |B r|^4 = (B r)^4 := by
    rw [show (4:ℕ) = 2*2 by decide]
    simp only [pow_mul,sq_abs]
  rw [he, ← div_eq_inv_mul]
  exact positivePart_le_fourth_div_cube hk

/-- The manuscript's threshold gives exactly the desired L¹ smallness for the
positive part of the radial derivative envelope. -/
theorem positivePart_threshold {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → ℝ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hB : eLpNorm B 4 μ ≠ ⊤) (hB₀ : 0 < eLpNorm B 4 μ) :
    let k := (a*(eLpNorm B 4 μ).toReal^4/δ) ^ (1/3:ℝ)
    0 < k ∧ ENNReal.ofReal a * eLpNorm (fun r => max (B r-k) 0) 1 μ ≤ ENNReal.ofReal δ := by
  let L := (eLpNorm B 4 μ).toReal
  let c := a*L^4/δ
  let k := c ^ (1/3:ℝ)
  have hL : 0 < L := ENNReal.toReal_pos hB₀.ne' hB
  have hc : 0 < c := div_pos (mul_pos ha (pow_pos hL _)) hδ
  have hk : 0 < k := Real.rpow_pos_of_pos hc _
  have hk₃ : k^3 = c := by
    dsimp only [k]
    rw [← Real.rpow_mul_natCast hc.le]
    norm_num
  change 0 < k ∧ ENNReal.ofReal a * eLpNorm (fun r => max (B r-k) 0) 1 μ ≤ ENNReal.ofReal δ
  refine ⟨hk,(mul_le_mul_right (positivePart_l1_le_fourth_moment μ B hk) _).trans_eq ?_⟩
  have he : eLpNorm B 4 μ = ENNReal.ofReal L := (ENNReal.ofReal_toReal hB).symm
  rw [he,hk₃, ← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ← ENNReal.ofReal_mul ha.le]
  congr 1
  dsimp [c]
  field_simp [ha.ne',hδ.ne',hL.ne']

theorem threshold_growth_rate {a δ L : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hL : 0 ≤ L) :
    a * (a*L^4/δ)^(1/3:ℝ) = δ^(-1/3:ℝ) * a^(4/3:ℝ) * L^(4/3:ℝ) := by
  have hl : a * a^(1/3:ℝ) = a^(4/3:ℝ) := by
    calc
      _ = a^(1:ℝ) * a^(1/3:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ha, show (1:ℝ)+1/3 = 4/3 by norm_num]
  have hL' : (L^4)^(1/3:ℝ) = L^(4/3:ℝ) := by
    rw [← Real.rpow_natCast_mul hL]
    norm_num
  have hd : (δ^(1/3:ℝ))⁻¹ = δ^(-1/3:ℝ) := by
    rw [← Real.rpow_neg hδ.le, neg_div]
  rw [Real.div_rpow (by positivity) hδ.le, Real.mul_rpow ha.le (by positivity),
    hL', ← mul_div_assoc, ← mul_assoc, hl, div_eq_mul_inv, hd]
  ring

private theorem min_add_positivePart (s k : ℝ) : min s k + max (s-k) 0 = s := by
  by_cases h : s ≤ k
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    ring

/-- Multiplying the actual source by the two factors is exact, including on
the zero set of the envelope. Both source estimates keep the same coefficient. -/
theorem radial_source_split {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → ℝ} {k a : ℝ} (hk : 0 ≤ k)
    (hB : ∀ r, 0 ≤ B r) (F : ι × Space → E) (N : ι × Space → ℝ)
    (hF : ∀ z, ‖F z‖ ≤ a*B ‖z.2‖*N z) :
    let H (z : ι × Space) := (min (B ‖z.2‖) k / B ‖z.2‖) • F z
    let G (z : ι × Space) := (max (B ‖z.2‖-k) 0 / B ‖z.2‖) • F z
    ∀ z, H z + G z = F z ∧ ‖H z‖ ≤ a * min (B ‖z.2‖) k * N z ∧
      ‖G z‖ ≤ a * max (B ‖z.2‖-k) 0 * N z := by
  intro H G z
  let b := B ‖z.2‖
  have hb : 0 ≤ b := hB _
  by_cases hzero : b = 0
  · have hf : F z = 0 := by
      apply norm_eq_zero.mp
      have hh := hF z
      change ‖F z‖ ≤ a*b*N z at hh
      simpa [hzero] using hh
    change (min b k / b) • F z + (max (b-k) 0 / b) • F z = F z ∧
      ‖(min b k / b) • F z‖ ≤ a*min b k*N z ∧ ‖(max (b-k) 0 / b) • F z‖ ≤ a*max (b-k) 0*N z
    simp [hf,hzero,min_eq_left hk,max_eq_right (neg_nonpos.mpr hk)]
  · have hpiece (y : ℝ) (hy : 0 ≤ y) : ‖(y/b) • F z‖ ≤ a*y*N z := by
      rw [norm_smul,Real.norm_of_nonneg (div_nonneg hy hb)]
      refine (mul_le_mul_of_nonneg_left (hF z) (div_nonneg hy hb)).trans_eq ?_
      change (y/b)*(a*b*N z) = a*y*N z
      field_simp [hzero]
    change (min b k / b) • F z + (max (b-k) 0 / b) • F z = F z ∧
      ‖(min b k / b) • F z‖ ≤ a*min b k*N z ∧ ‖(max (b-k) 0 / b) • F z‖ ≤ a*max (b-k) 0*N z
    refine ⟨?_,hpiece _ (le_min hb hk),hpiece _ (le_max_right ..)⟩
    rw [← add_smul, ← add_div, min_add_positivePart, div_self hzero, one_smul]

theorem radial_source_split_norms {ι E F : Type*} [MeasurableSpace ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : Measure ι) {B : ℝ → ℝ} {k a : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a)
    (hB : ∀ r, 0 ≤ B r) (hm : AntitoneOn B (Ioi 0)) (U : ι × Space → E) (J : ι × Space → F)
    (hJ : ∀ z, ‖J z‖ ≤ a*B ‖z.2‖*‖U z‖) :
    let H (z : ι × Space) := (min (B ‖z.2‖) k / B ‖z.2‖) • J z
    let G (z : ι × Space) := (max (B ‖z.2‖-k) 0 / B ‖z.2‖) • J z
    ordinaryNorm τ H ≤ ENNReal.ofReal (a*k) * ordinaryNorm τ U ∧
      sourceNorm τ G ≤ (2 * ENNReal.ofReal a * eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
        localEnergy τ U := by
  intro H G
  have h := radial_source_split hk hB J (fun z => ‖U z‖) hJ
  constructor
  · rw [ordinaryNorm, ordinaryNorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro t
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := a*k) _ 2
    apply Eventually.of_forall
    intro x
    exact ((h (t,x)).2.1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right ..) ha) (norm_nonneg _))
  · let b := fun r => max (B r-k) 0
    let D := fun r => a * b r
    have hD : AntitoneOn D (Ioi 0) := by
      intro r hr s hs hrs
      exact mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right (hm hr hs hrs) k) le_rfl) ha
    have hDp (r : ℝ) : 0 ≤ D r := mul_nonneg ha (le_max_right ..)
    have hE := (envelope_multipliers τ (U := U) (V := G) hD (fun r _ => hDp r)
      (Eventually.of_forall fun z _ => (h z).2.2)).1
    have e : eLpNorm D 1 (volume.restrict (Ioi 0)) = ENNReal.ofReal a * eLpNorm b 1 (volume.restrict (Ioi 0)) := by
      change eLpNorm (a • b) 1 (volume.restrict (Ioi 0)) = _
      rw [eLpNorm_const_smul,Real.enorm_of_nonneg ha]
    rw [e] at hE
    simpa only [← mul_assoc] using hE

end ChaplyginBlowup.Acoustic
