import ChaplyginBlowup.WeightedFlowSpatialPointwise
import ChaplyginBlowup.ManuscriptFlowOrderShift

/-! The two extra spatial orders in the weighted Sobolev embedding
preserve the logarithmic derivative class of the actual field. -/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 8700000 in
theorem exists_weightedSpatialPointwise_of_orderEnvelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    ∃ Cemb : ℝ, 1 ≤ Cemb ∧ ∀ {a R C G : ℝ} (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R)
      (hC : 1 ≤ C) (hG : 1 ≤ G) {u : Space → E} (hu : ContDiff ℝ ∞ u),
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      (∀ m, MemLp (iteratedFDeriv ℝ m u) 2 μ ∧
        lpNorm (iteratedFDeriv ℝ m u) 2 μ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
      ∀ m x, χ x*‖iteratedFDeriv ℝ m u x‖ ≤ Real.exp (Cemb*C*G*((m:ℝ)+1)^16) := by
  obtain ⟨B,hB,embed⟩ := exists_weightedSpatialFDeriv_pointwise_le_of_frechetL2 (E := E)
  let K := max 1 B
  let F := (2:ℝ)^16+8+Real.log K
  let Cemb := (3:ℝ)^16*F
  have hK : 1 ≤ K := le_max_left _ _
  have hF : 1 ≤ F := by
    dsimp only [F]
    have := Real.log_nonneg hK
    norm_num at ⊢
    linarith only [this]
  refine ⟨Cemb,one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤3^16) hF,?_⟩
  intro a R C G ha hR hC hG u hu χ μ hL2 m x
  let g := C*G
  let H := Real.exp g
  let A := (2:ℝ)^16*g
  let H' := K*H
  have hg : 1 ≤ g := one_le_mul_of_one_le_of_one_le hC hG
  have hH : 1 ≤ H := Real.one_le_exp (zero_le_one.trans hg)
  have hH' : 1 ≤ H' := one_le_mul_of_one_le_of_one_le hK hH
  have hA : 33 ≤ A := by
    dsimp only [A]
    norm_num
    linarith only [hg]
  have hA₀ := (by norm_num : (0:ℝ) ≤ 33).trans hA
  have hM (j : ℕ) (_ : j ≤ m+2) : MemLp (iteratedFDeriv ℝ j u) 2 μ ∧
      lpNorm (iteratedFDeriv ℝ j u) 2 μ ≤ H*weight j A 1 :=
    ⟨(hL2 j).1,(hL2 j).2.trans (manuscriptFlow_orderEnvelope_le_weight (zero_le_one.trans hC) hG j)⟩
  have hBnd := embed ha hR hA₀ le_rfl (zero_le_one.trans hH) hu m hM x
  rw [max_eq_left hA,mul_one] at hBnd
  have hWeight : 0 ≤ weight (m+2) A 6 := by unfold weight; positivity
  have hBound' : χ x*‖iteratedFDeriv ℝ m u x‖ ≤ H'*weight (m+2) A 6 :=
    hBnd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hH)) hWeight)
  have hSix : Real.log 6 ≤ 5 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have hLog : Real.log H'+Real.log 6+A+2 ≤ (F*C)*G := by
    dsimp only [H',H,A]
    rw [Real.log_mul (zero_lt_one.trans_le hK).ne' (Real.exp_ne_zero _),Real.log_exp]
    have hKlog : Real.log K ≤ Real.log K*g := le_mul_of_one_le_right (Real.log_nonneg hK) hg
    have hId : (F*C)*G = ((2:ℝ)^16+8+Real.log K)*g := by dsimp only [g,F]; ring
    rw [hId,add_mul,add_mul]
    linarith only [hKlog,hSix,hg]
  have hFinal := manuscriptFlow_scaledWeight_shift_le_orderEnvelope hG hH' (by norm_num : (1:ℝ)≤6)
    hA₀ hLog (m := m) (j := m+2) (s := 2) le_rfl
  refine hBound'.trans ?_
  simpa only [Cemb,show ((2:ℕ):ℝ)+1=3 by norm_num,mul_assoc] using hFinal

end ChaplyginBlowup.Acoustic
