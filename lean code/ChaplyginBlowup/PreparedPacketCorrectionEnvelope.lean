import ChaplyginBlowup.RadialPowerEnvelope
import ChaplyginBlowup.CoupledInverseThreshold

/-! A weighted physical correction adds precisely the power envelope of
the correction weight to the original radial budget. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

theorem preparedPacket_radialBudget_add_weightedCorrection {E : Type*} [NormedAddCommGroup E]
    {T a R k : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hk : 0 ≤ k)
    (B : ℝ → ℝ) (hB : Measurable B) (hBM : AntitoneOn B (Ioi 0)) (hB₀ : ∀ r, 0 ≤ B r)
    (g w : SpaceTime → E) (hG : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖g (t,x)‖ ≤ B ‖x‖)
    (hW : ∀ t ∈ Ioo (0:ℝ) T, ∀ x, conjugatingWeight a R x*‖w (t,x)‖ ≤ k) :
    let μ := (volume : Measure ℝ).restrict (Ioi 0)
    let Bc := radialPowerEnvelope a R
    let M (f : ℝ → ℝ) := eLpNorm f 1 μ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm f 4 μ
    let Bnew := B+k • Bc
    Measurable Bnew ∧ AntitoneOn Bnew (Ioi 0) ∧ (∀ r, 0 ≤ Bnew r) ∧
      (∀ t ∈ Ioo (0:ℝ) T, ∀ x, ‖g (t,x)+w (t,x)‖ ≤ Bnew ‖x‖) ∧
      M Bnew ≤ M B+ENNReal.ofReal k*M Bc := by
  intro μ Bc M Bnew
  have hBc := radialPowerEnvelope_continuous a R
  have hMono := radialPowerEnvelope_antitone ha hR
  have hNonneg (r : ℝ) : 0 ≤ Bc r := (radialPowerEnvelope_pos a R r).le
  have hBnewM : Measurable Bnew := hB.add ((hBc.const_smul k).measurable)
  refine ⟨hBnewM,?_,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact add_le_add (hBM hx hy hxy) (mul_le_mul_of_nonneg_left (hMono hxy) hk)
  · intro r
    exact add_nonneg (hB₀ r) (mul_nonneg hk (hNonneg r))
  · intro t ht x
    have hWeight := conjugatingWeight_pos a R x
    have hUnweight : ‖w (t,x)‖ ≤ k*(conjugatingWeight a R x)⁻¹ := by
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ hWeight).mpr ((mul_comm _ _).trans_le (hW t ht x))
    exact (norm_add_le _ _).trans (add_le_add (hG t ht x)
      (hUnweight.trans (mul_le_mul_of_nonneg_left (inverse_conjugatingWeight_le_radialPowerEnvelope ha hR x) hk)))
  · have h₁ : eLpNorm Bnew 1 μ ≤ eLpNorm B 1 μ+eLpNorm (k • Bc) 1 μ :=
      eLpNorm_add_le hB.aestronglyMeasurable (hBc.const_smul k).aestronglyMeasurable (by norm_num)
    have h₄ : eLpNorm Bnew 4 μ ≤ eLpNorm B 4 μ+eLpNorm (k • Bc) 4 μ :=
      eLpNorm_add_le hB.aestronglyMeasurable (hBc.const_smul k).aestronglyMeasurable (by norm_num)
    have hSum : M Bnew ≤ M B+M (k • Bc) := by
      dsimp only [M]
      rw [← add_add_add_comm,← mul_add]
      exact add_le_add h₁ (mul_le_mul_right h₄ _)
    rw [show M (k • Bc) = ENNReal.ofReal k*M Bc from by
      simpa only [Real.enorm_of_nonneg hk] using radial_inverse_budget_smul T k Bc] at hSum
    exact hSum

end ChaplyginBlowup.Acoustic
