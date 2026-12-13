import ChaplyginBlowup.WeightedFlowSpatialEnvelopePointwise
import ChaplyginBlowup.PiolaCoefficientSpatialAlgebra

/-! The finite-dimensional Hilbert embedding is applied to the entries
of the actual Jacobian and then read back in the operator norm. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem flow_cost_mul_orderEnvelope {D C G : ℝ} (hD : 1 ≤ D)
    (hC : 0 ≤ C) (hG : 1 ≤ G) (m : ℕ) :
    D*Real.exp (C*G*((m:ℝ)+1)^16) ≤ Real.exp ((C+Real.log D)*G*((m:ℝ)+1)^16) := by
  let x := ((m:ℝ)+1)^16
  have hx : 1 ≤ x := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hh : 1 ≤ G*x := one_le_mul_of_one_le_of_one_le hG hx
  have h := le_mul_of_one_le_right (Real.log_nonneg hD) hh
  rw [← Real.exp_log (zero_lt_one.trans_le hD),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [Real.log_exp]
  change Real.log D+C*G*x ≤ (C+Real.log D)*G*x
  nlinarith only [h]

set_option maxHeartbeats 12500000 in
theorem exists_weightedFlowMatrixPointwise_of_orderEnvelope :
    ∃ Cemb : ℝ, 1 ≤ Cemb ∧ ∀ {a R C G : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
      (hC : 1 ≤ C) (hG : 1 ≤ G) {F : Space → Space →L[ℝ] Space} (hF : ContDiff ℝ ∞ F),
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      (∀ m, MemLp (iteratedFDeriv ℝ m F) 2 μ ∧
        lpNorm (iteratedFDeriv ℝ m F) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
      ∀ m x, χ x*‖iteratedFDeriv ℝ m F x‖ ≤ Real.exp (Cemb*C*G*((m:ℝ)+1)^16) := by
  obtain ⟨C₀,hC₀,embed⟩ := exists_weightedSpatialPointwise_of_orderEnvelope (E := SpatialMatrixEntries)
  let L := spatialOperatorEntries
  let P := spatialMatrixAction
  let A := max 1 ‖L‖
  let B := max 1 ‖P‖
  let Cemb := C₀*(1+Real.log A)+Real.log B
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hLogA := Real.log_nonneg hA
  have hLogB := Real.log_nonneg hB
  refine ⟨Cemb,(one_le_mul_of_one_le_of_one_le hC₀ (le_add_of_nonneg_right hLogA)).trans
    (le_add_of_nonneg_right hLogB),?_⟩
  intro a R C G ha hR hC hG F hF χ μ hL2 m x
  let W := L ∘ F
  let C₁ := (1+Real.log A)*C
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hLogA) hC
  have hW : ContDiff ℝ ∞ W := L.contDiff.comp hF
  have hAline (m : ℕ) : A*Real.exp (C*G*((m:ℝ)+1)^16) ≤ Real.exp (C₁*G*((m:ℝ)+1)^16) := by
    refine (flow_cost_mul_orderEnvelope hA (zero_le_one.trans hC) hG m).trans (Real.exp_le_exp.mpr ?_)
    have hL : Real.log A ≤ Real.log A*C := le_mul_of_one_le_right hLogA hC
    have hCline : C+Real.log A ≤ C₁ := by dsimp only [C₁]; nlinarith only [hL]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCline (zero_le_one.trans hG)) (by positivity)
  have hwL2 (j : ℕ) : MemLp (iteratedFDeriv ℝ j W) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ j W) 2 μ ≤ Real.exp (C₁*G*((j:ℝ)+1)^16) := by
    let u := iteratedFDeriv ℝ j F
    let w := iteratedFDeriv ℝ j W
    let J := ENat.natCast_le_of_coe_top_le_withTop le_rfl j
    have hPoint (y : Space) : ‖w y‖ ≤ ‖(A • u) y‖ := by
      rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (zero_le_one.trans hA)]
      exact (L.norm_iteratedFDeriv_comp_left hF.contDiffAt J).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hDom : MemLp (A • u) 2 μ := (hL2 j).1.const_smul A
    have hMem : MemLp w 2 μ := hDom.norm.mono' (hW.continuous_iteratedFDeriv J).aestronglyMeasurable
      (Eventually.of_forall hPoint)
    refine ⟨hMem,(lpNorm_mono_real hDom.norm hPoint).trans ?_⟩
    rw [lpNorm_norm hDom.1,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (zero_le_one.trans hA)]
    exact (mul_le_mul_of_nonneg_left (hL2 j).2 (zero_le_one.trans hA)).trans (hAline j)
  have hSP := embed ha hR hC₁ hG hW hwL2 m x
  have hPW : P ∘ W = F := funext fun y => spatialMatrixAction_entries (F y)
  have hD (j : ℕ) (y : Space) : ‖iteratedFDeriv ℝ j F y‖ ≤ B*‖iteratedFDeriv ℝ j W y‖ := by
    rw [← hPW]
    exact (P.norm_iteratedFDeriv_comp_left hW.contDiffAt (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hχ : 0 ≤ χ x := (conjugatingWeight_pos a R x).le
  calc
    _ ≤ B*(χ x*‖iteratedFDeriv ℝ m W x‖) := (mul_le_mul_of_nonneg_left (hD m x) hχ).trans_eq (by ring)
    _ ≤ B*Real.exp (C₀*C₁*G*((m:ℝ)+1)^16) := mul_le_mul_of_nonneg_left hSP (zero_le_one.trans hB)
    _ ≤ _ := by
      refine (flow_cost_mul_orderEnvelope hB (by positivity) hG m).trans (Real.exp_le_exp.mpr ?_)
      have hL : Real.log B ≤ Real.log B*C := le_mul_of_one_le_right hLogB hC
      have hCline : C₀*C₁+Real.log B ≤ Cemb*C := by dsimp only [Cemb,C₁]; nlinarith only [hL]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCline (zero_le_one.trans hG)) (by positivity)

end ChaplyginBlowup.Acoustic
