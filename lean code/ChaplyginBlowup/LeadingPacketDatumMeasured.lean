import ChaplyginBlowup.LeadingPacketDatumWeight
import ChaplyginBlowup.ProfileMixedWordBilinearWeight
import ChaplyginBlowup.TransverseLabelAngleMeasure

/-! Put the actual prescribed datum in the two original measured word norms
on the cutoff label ball and one period in the angle. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_leadingPacket_prescribedDatum_measured_weight :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ℓ ν : ℝ}, 0 < ℓ → 0 < ν → ν ≤ 1 → ∀ a₀ : E,
      let a (p : Space × ℝ) :=
        (ManuscriptPacketCutoff.scaledSpatialCutoff ℓ p.1 * ManuscriptPacketAngle.profile ν p.2) • a₀
      let r₀ := 2 * max (C * ℓ⁻¹) (C * ν⁻¹)
      ∀ {ρ R A r : ℝ}, 0 ≤ A → r₀ ≤ r → ∀ m,
        let μ₂ := transverseWeightedLabelAngleMeasure ℓ ρ R
        let μTop := transverseLabelAngleMeasure ℓ
        let j (p : transverseLabelAngleRegion ℓ) := orderedWordJet transverseLabelAngleAxis a p.val m
        MemLp j 2 μ₂ ∧ MemLp j ∞ μTop ∧
          lpNorm j 2 μ₂ + lpNorm j ∞ μTop ≤
            ((3 * C^2 * ‖a₀‖) * (Real.sqrt (μ₂.real univ) + 1)) * weight m A r := by
  obtain ⟨C, hC, hDatum⟩ := exists_leadingPacket_prescribedDatum_word_weight (E := E)
  refine ⟨C, hC, ?_⟩
  intro ℓ ν hℓ hν hν₁ a₀ a r₀ ρ R A r hA hr m μ₂ μTop j
  obtain ⟨ha, hWord⟩ := hDatum hℓ hν hν₁ a₀
  let H := (3 * C^2 * ‖a₀‖) * weight m A r
  have hC₀ := zero_le_one.trans hC
  have hr₀ : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  have hR₀ := hr₀.trans hr
  have hH : 0 ≤ H := by dsimp only [H, weight]; positivity
  have hW : weight m 0 r₀ ≤ weight m A r := by
    unfold weight
    refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hr _) (sq_nonneg _)) ?_
      (Real.exp_pos _).le (by positivity)
    exact Real.exp_le_exp.mpr (by simp only [zero_mul]; positivity)
  have hNorm (p : transverseLabelAngleRegion ℓ) : ‖j p‖ ≤ H := by
    exact (hWord m p.val).trans (mul_le_mul_of_nonneg_left hW (by positivity))
  have hJ : Continuous j := by
    change Continuous (fun p : transverseLabelAngleRegion ℓ => orderedWordJet transverseLabelAngleAxis a p.val m)
    simpa only [one_smul, Function.comp_def, a] using
      (continuous_orderedWordJet_smul transverseLabelAngleAxis 1 ha m).comp
      (continuous_subtype_val : Continuous (Subtype.val : transverseLabelAngleRegion ℓ → _))
  have hDom₂ (p : transverseLabelAngleRegion ℓ) : ‖j p‖ ≤ H * ‖(1 : ℝ)‖ := by
    simpa only [norm_one, mul_one] using hNorm p
  have h₂ := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hJ.aestronglyMeasurable
    (memLp_const (1 : ℝ) (μ := μ₂) (p := 2)) hH hDom₂
  have hTop := memLp_and_lpNorm_le_of_pointwise_norm_le_mul hJ.aestronglyMeasurable
    (memLp_const (1 : ℝ) (μ := μTop) (p := ∞)) hH hDom₂
  have hConst₂ : lpNorm (fun _ : transverseLabelAngleRegion ℓ => (1 : ℝ)) 2 μ₂ =
      Real.sqrt (μ₂.real univ) := by
    rw [lpNorm_const' (by norm_num) (by norm_num), norm_one, one_mul, Real.sqrt_eq_rpow]
    norm_num
  have hConstTop : lpNorm (fun _ : transverseLabelAngleRegion ℓ => (1 : ℝ)) ∞ μTop ≤ 1 := by
    by_cases hμ : μTop = 0
    · simp [hμ]
    · simp [lpNorm_const (by simp : (∞ : ℝ≥0∞) ≠ 0) hμ]
  refine ⟨h₂.1, hTop.1, ?_⟩
  calc
    _ ≤ H * Real.sqrt (μ₂.real univ) + H * 1 :=
      add_le_add (h₂.2.trans_eq (congrArg (H * ·) hConst₂))
        (hTop.2.trans (mul_le_mul_of_nonneg_left hConstTop hH))
    _ = _ := by dsimp only [H]; ring

end ChaplyginBlowup.Ray
