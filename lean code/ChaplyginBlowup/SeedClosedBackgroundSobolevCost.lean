import ChaplyginBlowup.SeedWeightedSpatialSobolevTraceCost
import ChaplyginBlowup.ManuscriptInverseNorm

/-! For the exact parent the two residual contributions to the
manuscript background norm are zero. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight TimeSobolev

private theorem norm_spatialSobolevTraceSize_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (m : ℕ) :
    ‖spatialSobolevTraceSize (0 : List Space → Trace T (HilbertSpatialL2 E)) m‖ = 0 := by
  have h := spatialSobolevTraceSize_le_of_wordBounds m
    (0 : List Space → Trace T (HilbertSpatialL2 E)) (M := 0) le_rfl (by simp)
  exact le_antisymm (h.trans_eq (mul_zero _)) (norm_nonneg _)

set_option maxHeartbeats 9000000 in
theorem exists_exact_parent_manuscript_sobolev_cost :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T A r M θ : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r) (hM : 0 ≤ M) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (V : List Space → Trace T EnergySpace),
      (∀ m, ‖spatialSobolevTraceSize V m‖ ≤ M*weight m A (2*r)) →
      let E := (2*r)^2*Real.exp (C*(1+A)*3^16*(θ⁻¹)^15)
      let B := 1+Sobolev.angularFourierFactor*M*E
      ∀ m, manuscriptBackgroundSobolevNorm m V 0 0 ≤ B*weight m (A+θ*(1+A)) (2*r) := by
  obtain ⟨C,hC,shift⟩ := lemma_3_4
  refine ⟨C,hC,?_⟩
  intro T A r M θ hA hr hM hθ hθ₁ V hW E B m
  have hR : 1 ≤ 2*r := by linarith only [hr]
  have hA' : 0 ≤ A+θ*(1+A) := by positivity
  have hShift : weight (m+2) A (2*r) ≤ E*weight m (A+θ*(1+A)) (2*r) := by
    simpa only [zero_mul,Real.exp_zero,one_mul,add_zero,Nat.cast_ofNat,
      show (1:ℝ)+2 = 3 by norm_num,E] using (shift m 2 A 0 (2*r) θ hA le_rfl hR hθ hθ₁).1
  have hOne : 1 ≤ weight m (A+θ*(1+A)) (2*r) := by
    simpa [weight] using weight_mono_order hA' hR (Nat.zero_le m)
  have hScale : 0 ≤ Sobolev.angularFourierFactor := Sobolev.angularFourierFactor_pos.le
  have hBig := mul_le_mul_of_nonneg_left
    ((hW (m+2)).trans (mul_le_mul_of_nonneg_left hShift hM)) hScale
  rw [manuscriptBackgroundSobolevNorm,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hScale,
    norm_spatialSobolevTraceSize_zero,norm_spatialSobolevTraceSize_zero,mul_zero,add_zero,add_zero]
  calc
    _ ≤ weight m (A+θ*(1+A)) (2*r) +
          Sobolev.angularFourierFactor*(M*(E*weight m (A+θ*(1+A)) (2*r))) := add_le_add hOne hBig
    _ = _ := by dsimp only [B]; ring

end ChaplyginBlowup.Seed
