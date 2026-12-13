import ChaplyginBlowup.MomentumTime
import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.EnvelopeMultipliers
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The raw skew-pressure feedback and mass residual obey the radial
costs directly on the physical solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic

theorem sourceNorm_add_on_slab {E : Type*} [NormedAddCommGroup E]
    (τ : Measure ℝ) {F G : SpaceTime → E}
    (hF : AEStronglyMeasurable F (τ.prod (volume : Measure Space)))
    (hG : AEStronglyMeasurable G (τ.prod (volume : Measure Space))) :
    sourceNorm τ (F+G) ≤ sourceNorm τ F+sourceNorm τ G := by
  unfold sourceNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [← mul_add]
  exact mul_le_mul_right (eLpNorm_add_le hF.restrict hG.restrict (by norm_num)) _

theorem acoustic_radial_feedback_costs (τ : Measure ℝ) (U : Variables ℝ)
    {B : ℝ → ℝ} (hB : ∀ r ∈ Ioi 0, 0 ≤ B r) (hMono : AntitoneOn B (Ioi 0))
    {Ω : SpaceTime → Space →L[ℝ] Space} {γ : SpaceTime → ℝ}
    (hCoeff : ∀ᵐ z ∂τ.prod (volume : Measure Space), 0 < ‖z.2‖ →
      ‖Ω z‖ ≤ B ‖z.2‖ ∧ |γ z| ≤ B ‖z.2‖) :
    let P (z : SpaceTime) := -(Ω z (U.q z))
    let Q (z : SpaceTime) := 2*γ z*U.p z
    let X := localEnergy τ U.size
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    sourceNorm τ P ≤ 2 * eLpNorm B 1 μ * X ∧
    sourceNorm τ Q ≤ 4 * eLpNorm B 1 μ * X ∧
    eLpNorm P 2 (τ.prod volume) ≤ (2:ℝ≥0∞)^((2:ℝ)⁻¹) * eLpNorm B 2 μ * X := by
  intro P Q X μ
  have hP : ∀ᵐ z ∂τ.prod volume, 0 < ‖z.2‖ → ‖P z‖ ≤ B ‖z.2‖ * ‖U.size z‖ := by
    filter_upwards [hCoeff] with z hz hr
    have hp := (Ω z).le_of_opNorm_le (hz hr).1 (U.q z)
    rw [show P z = -(Ω z (U.q z)) from rfl,norm_neg,
      Real.norm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _)]
    exact hp.trans (mul_le_mul_of_nonneg_left (U.components_le_size z).2.1 (hB _ hr))
  let Q₀ (z : SpaceTime) := γ z*U.p z
  have hQ : ∀ᵐ z ∂τ.prod volume, 0 < ‖z.2‖ → ‖Q₀ z‖ ≤ B ‖z.2‖ * ‖U.size z‖ := by
    filter_upwards [hCoeff] with z hz hr
    change ‖γ z*U.p z‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs (γ z),Real.norm_eq_abs (U.p z),
      Real.norm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _)]
    exact mul_le_mul (hz hr).2 (U.components_le_size z).1 (abs_nonneg _) (hB _ hr)
  obtain ⟨hP₁,_,hP₂⟩ := envelope_multipliers τ hMono hB hP
  refine ⟨hP₁,?_,hP₂⟩
  have hDouble : Q = (2:ℝ) • Q₀ := by
    funext z
    change 2*γ z*U.p z = 2*(γ z*U.p z)
    ring
  have hFactor : sourceNorm τ Q = 2 * sourceNorm τ Q₀ := by
    rw [hDouble]
    simp only [sourceNorm,shellL2,eLpNorm_const_smul,← mul_left_comm ‖(2:ℝ)‖ₑ,ENNReal.tsum_mul_left]
    norm_num [Real.enorm_eq_ofReal (by norm_num : (0:ℝ) ≤ 2)]
  rw [hFactor]
  exact (mul_le_mul_right (envelope_multipliers τ hMono hB hQ).1 2).trans_eq (by
    rw [← mul_assoc,← mul_assoc]
    norm_num <;> rfl)

theorem absorb_finite_acoustic_feedback {X A θ : ℝ≥0∞}
    (hX : X ≠ ⊤) (hθ : θ ≤ (2:ℝ≥0∞)⁻¹) (h : X ≤ A+θ*X) : X ≤ 2*A := by
  by_cases hA : A = ⊤
  · simp [hA]
  have hθTop : θ ≠ ⊤ := (hθ.trans_lt (by norm_num)).ne
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA,ENNReal.mul_ne_top hθTop hX⟩) h
  rw [ENNReal.toReal_add hA (ENNReal.mul_ne_top hθTop hX),ENNReal.toReal_mul] at hR
  have hb : θ.toReal ≤ 1/2 := by
    simpa only [ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div] using
      ENNReal.toReal_mono (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ ⊤) hθ
  apply (ENNReal.toReal_le_toReal hX (ENNReal.mul_ne_top (by norm_num) hA)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  have hc := mul_le_mul_of_nonneg_right hb (ENNReal.toReal_nonneg (a := X))
  linarith only [hR,hc]

end ChaplyginBlowup.Acoustic
