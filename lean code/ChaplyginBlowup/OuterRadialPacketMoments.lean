import ChaplyginBlowup.RadialPowerEnvelope
import ChaplyginBlowup.OuterUniformTailBudget

/-! Radial moments of the compact leading packet and its two power-law tails
in the physical outer iteration. Integrals use the one-dimensional radius. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace ChaplyginBlowup.Acoustic

/-- The first radius is the diameter of the packet support; the other two
are the mean-profile and correction weights. -/
def outerPacketRadialEnvelope (a : ℝ) (d R : Fin 3 → ℝ) (r : ℝ) : ℝ :=
  d 0 * (Ico 0 (R 0)).indicator (fun _ => (1 : ℝ)) r +
  d 1 * radialPowerEnvelope a (R 1) r + d 2 * radialPowerEnvelope a (R 2) r

theorem outerPacketRadialEnvelope_nonneg {a : ℝ} {d R : Fin 3 → ℝ}
    (hd : ∀ i, 0 ≤ d i) (r : ℝ) : 0 ≤ outerPacketRadialEnvelope a d R r := by
  have hi : 0 ≤ (Ico 0 (R 0)).indicator (fun _ => (1 : ℝ)) r := by
    by_cases h : r ∈ Ico 0 (R 0) <;> simp [h]
  exact add_nonneg (add_nonneg (mul_nonneg (hd 0) hi)
    (mul_nonneg (hd 1) (radialPowerEnvelope_pos _ _ _).le))
    (mul_nonneg (hd 2) (radialPowerEnvelope_pos _ _ _).le)

private theorem measurable_outerPacketRadialEnvelope (a : ℝ) (d R : Fin 3 → ℝ) :
    Measurable (outerPacketRadialEnvelope a d R) :=
  ((measurable_const.mul (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.mul (radialPowerEnvelope_continuous a (R 1)).measurable)).add
    (measurable_const.mul (radialPowerEnvelope_continuous a (R 2)).measurable)

theorem eLpNorm_outerPacketRadialEnvelope {a : ℝ} {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hp : 0 < p.toReal) (hap : 1 < a*p.toReal) (d R : Fin 3 → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i, 0 < R i) :
    eLpNorm (outerPacketRadialEnvelope a d R) p (volume.restrict (Ioi (0:ℝ))) ≤
      ENNReal.ofReal ((1+(a*p.toReal-1)⁻¹)^(1/p.toReal)*
        ∑ i, d i*(R i)^(1/p.toReal)) := by
  apply le_trans _ (eLpNorm_radialPowerEnvelope_sum (a := a) Finset.univ hp₁ hp hap d R
    (fun i _ => hd i) (fun i _ => hR i))
  apply eLpNorm_mono_real
  intro r
  rw [Real.norm_eq_abs,abs_of_nonneg (outerPacketRadialEnvelope_nonneg hd r)]
  have hi : (Ico 0 (R 0)).indicator (fun _ => (1 : ℝ)) r ≤ radialPowerEnvelope a (R 0) r := by
    by_cases h : r ∈ Ico 0 (R 0)
    · have hr : r ∈ Iio (R 0) := h.2
      rw [indicator_of_mem h]
      simpa only [indicator_of_mem hr] using indicator_ball_le_radialPowerEnvelope a (hR 0) r
    · rw [indicator_of_notMem h]
      exact (radialPowerEnvelope_pos _ _ _).le
  simp only [Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul,outerPacketRadialEnvelope]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi (hd 0)) le_rfl) le_rfl

/-- Both moments and the integral consumed by the endpoint argument belong
to the same envelope, including its sharp support cutoff. -/
theorem outerPacketRadialEnvelope_moments {a : ℝ} (ha : 1 < a) (d R : Fin 3 → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hR : ∀ i, 0 < R i) :
    let B := outerPacketRadialEnvelope a d R
    let ν := volume.restrict (Ioi (0:ℝ))
    let C₁ := 1+(a-1)⁻¹
    let C₄ := (1+(4*a-1)⁻¹)^(1/4:ℝ)
    IntegrableOn B (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), B r) ≤ C₁*(∑ i, d i*R i) ∧
      eLpNorm B 4 ν ≤ ENNReal.ofReal (C₄*(∑ i, d i*(R i)^(1/4:ℝ))) := by
  intro B ν C₁ C₄
  have h₁ : eLpNorm B 1 ν ≤ ENNReal.ofReal (C₁*(∑ i, d i*R i)) := by
    simpa only [B,ν,C₁,ENNReal.toReal_one,mul_one,div_one,Real.rpow_one] using
      eLpNorm_outerPacketRadialEnvelope (a := a) (p := 1) le_rfl (by simp)
        (by simpa only [ENNReal.toReal_one,mul_one] using ha) d R hd hR
  have h₄ : eLpNorm B 4 ν ≤ ENNReal.ofReal (C₄*(∑ i, d i*(R i)^(1/4:ℝ))) := by
    simpa only [B,ν,C₄,ENNReal.toReal_ofNat,mul_comm a 4] using
      eLpNorm_outerPacketRadialEnvelope (a := a) (p := 4) (by norm_num) (by norm_num)
        (by rw [ENNReal.toReal_ofNat]; linarith only [ha]) d R hd hR
  have hMeas : AEStronglyMeasurable B ν := (measurable_outerPacketRadialEnvelope a d R).aestronglyMeasurable
  have hInt : Integrable B ν := memLp_one_iff_integrable.mp ⟨hMeas,h₁.trans_lt ENNReal.ofReal_lt_top⟩
  have hCost : 0 ≤ C₁*(∑ i, d i*R i) := by
    exact mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr ha.le)))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (hR i).le)
  have hIntegral : ∫ r, B r ∂ν = (eLpNorm B 1 ν).toReal := by
    have h := integral_norm_eq_lintegral_enorm hMeas
    simpa only [eLpNorm_one_eq_lintegral_enorm,Real.norm_eq_abs,
      abs_of_nonneg (outerPacketRadialEnvelope_nonneg hd _),B] using h
  refine ⟨hInt,?_,h₄⟩
  change (∫ r, B r ∂ν) ≤ _
  rw [hIntegral]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq (ENNReal.toReal_ofReal hCost)

end ChaplyginBlowup.Acoustic
