import ChaplyginBlowup.OrdinarySource
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Bound the radial multiplier terms at the two time endpoints. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Helmholtz

def radialWeight (R : ℝ) (x : Space) : ℝ := (max ‖x‖ R)⁻¹

def radialMultiplier (R : ℝ) (x : Space) : Space := radialWeight R x • x

theorem radialMultiplier_norm {R : ℝ} (hR : 0 < R) (x : Space) : ‖radialMultiplier R x‖ ≤ 1 := by
  have hp : 0 < max ‖x‖ R := hR.trans_le (le_max_right ..)
  rw [radialMultiplier,radialWeight,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left (le_max_left ‖x‖ R) (inv_nonneg.mpr hp.le)).trans_eq
    (inv_mul_cancel₀ hp.ne')

private abbrev Gradients := gradientSpace (volume : Measure Space)

def momentumFactor (R : ℝ) (g : Gradients) (x : Space) : ℝ :=
  ⟪radialMultiplier R x,g.val x⟫ + radialWeight R x * potentialOf g x

/-- The endpoint estimate is independent of the radius, for the actual gradient
and its L⁶ potential. The signed Morawetz integral is absolutely convergent. -/
theorem momentum_bound {R : ℝ} (hR : 0 < R) (g : Gradients) (p : ScalarL2) :
    Integrable (fun x => p x * momentumFactor R g x) volume ∧
    ‖∫ x, p x * momentumFactor R g x‖ₑ ≤ ‖p‖ₑ * (3 * ‖g.val‖ₑ) := by
  have hw : Measurable (radialWeight R) := (continuous_norm.measurable.max measurable_const).inv
  have hX : StronglyMeasurable (radialMultiplier R) := (hw.smul measurable_id).stronglyMeasurable
  have hM : AEStronglyMeasurable (momentumFactor R g) volume :=
    (hX.aestronglyMeasurable.inner (𝕜 := ℝ) (Lp.aestronglyMeasurable g.val)).add
      (hw.stronglyMeasurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (potentialOf g)))
  have hu : AEStronglyMeasurable (fun x => potentialOf g x / ‖x‖) volume :=
    ((Lp.stronglyMeasurable (potentialOf g)).measurable.div continuous_norm.measurable).aestronglyMeasurable
  have hm : ∀ᵐ x ∂volume, ‖momentumFactor R g x‖ ≤ ‖g.val x‖ + ‖potentialOf g x / ‖x‖‖ := by
    filter_upwards [volume.ae_ne (0:Space)] with x hx
    have hn := norm_pos_iff.mpr hx
    have hd := hn.trans_le (le_max_left ‖x‖ R)
    have h₁ : ‖⟪radialMultiplier R x,g.val x⟫‖ ≤ ‖g.val x‖ := by
      exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        ((mul_le_mul_of_nonneg_right (radialMultiplier_norm hR x) (norm_nonneg _)).trans_eq (one_mul _))
    have h₂ : ‖radialWeight R x * potentialOf g x‖ ≤ ‖potentialOf g x / ‖x‖‖ := by
      rw [radialWeight,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),norm_div,
        Real.norm_of_nonneg (norm_nonneg x),div_eq_mul_inv,mul_comm ‖potentialOf g x‖]
      exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ hd hn).mpr (le_max_left ..)) (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hfactor : eLpNorm (momentumFactor R g) 2 volume ≤ 3 * ‖g.val‖ₑ := by
    have htri := eLpNorm_add_le (Lp.aestronglyMeasurable g.val).norm hu.norm (by norm_num : (1:ℝ≥0∞) ≤ 2)
    calc
      _ ≤ eLpNorm ((fun x => ‖g.val x‖) + (fun x => ‖potentialOf g x / ‖x‖‖)) 2 volume := eLpNorm_mono_ae_real hm
      _ ≤ ‖g.val‖ₑ + eLpNorm (fun x => potentialOf g x / ‖x‖) 2 volume := by
        simpa only [eLpNorm_norm,Lp.enorm_def] using htri
      _ ≤ ‖g.val‖ₑ + 2 * ‖g.val‖ₑ := add_le_add_right (Hardy.homogeneous_hardy (potentialOf_mem g)) _
      _ = _ := by rw [show (3:ℝ≥0∞) = 1+2 by norm_num,add_mul,one_mul]
  have hprod := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm (p := 2) (q := 2) (r := 1)
    (Lp.aestronglyMeasurable p) hM (fun a b : ℝ => a*b) 1
    (Eventually.of_forall fun x => by simp [norm_mul])
  have habs : (∫⁻ x, ‖p x * momentumFactor R g x‖ₑ) ≤ ‖p‖ₑ * (3 * ‖g.val‖ₑ) := by
    apply le_trans _ (mul_le_mul_right hfactor ‖p‖ₑ)
    simpa only [eLpNorm_one_eq_lintegral_enorm,ENNReal.coe_one,one_mul,Lp.enorm_def] using hprod
  exact ⟨⟨(Lp.aestronglyMeasurable p).mul hM, habs.trans_lt (by finiteness)⟩,
    (enorm_integral_le_lintegral_enorm _).trans habs⟩

end ChaplyginBlowup.Acoustic
