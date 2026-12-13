import ChaplyginBlowup.WeightedFlowSpatialJetComposition
import ChaplyginBlowup.ManuscriptFlowOrderEnvelope
import ChaplyginBlowup.DerivativeWeightOrderEnvelope

/-! The partition bound for composition absorbs its Jacobian, profile,
and derivative costs with the same logarithmic gauge. -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

set_option maxHeartbeats 6500000 in
theorem weightedFlow_spatialJets_comp_orderEnvelope {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Space → Space} {f : Space → E}
    (hX : ContDiff ℝ ∞ X) (hf : ContDiff ℝ ∞ f) (μ : Measure Space)
    {C G : ℝ} (hC : 1 ≤ C) (hG : 1 ≤ G)
    (hMap : μ.map X ≤ ENNReal.ofReal (Real.exp (C*G)) • μ)
    (hXJet : ∀ j, 0 < j → ∀ x, ‖iteratedFDeriv ℝ j X x‖ ≤ Real.exp (C*G*((j:ℝ)+1)^16))
    (hfJet : ∀ j, eLpNorm (iteratedFDeriv ℝ j f) 2 μ ≤ ENNReal.ofReal (Real.exp (C*G*((j:ℝ)+1)^16)))
    (m : ℕ) : eLpNorm (iteratedFDeriv ℝ m (f ∘ X)) 2 μ ≤
      ENNReal.ofReal (Real.exp (((2:ℝ)^17+7)*C*G*((m:ℝ)+1)^16)) := by
  let B := C*G
  let D := Real.exp B
  let A := (2:ℝ)^16*B
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC hG
  have hD : 1 ≤ D := Real.one_le_exp (zero_le_one.trans hB)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hBase (j : ℕ) : Real.exp (C*G*((j:ℝ)+1)^16) ≤ D*weight j A 1 :=
    manuscriptFlow_orderEnvelope_le_weight (zero_le_one.trans hC) hG j
  have h := weightedFlow_spatialJets_comp_of_map_le hX hf (by norm_num : (1:ℝ≥0∞)≤2)
    (by positivity : 0≤D) hA (by positivity : 0≤D) (by positivity : 0≤D) zero_le_one zero_le_one hMap
    (fun j hj x => (hXJet j hj x).trans (hBase j))
    (fun j => (hfJet j).trans (ENNReal.ofReal_le_ofReal (hBase j))) m
  let H := D^(1/2:ℝ)*D
  let K := (D+2)*Real.exp A
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hD (by norm_num)) hD
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by linarith only [hD]) (Real.one_le_exp hA)
  have hHlog : Real.log H ≤ 2*B := by
    have hDpos : 0 < D := zero_lt_one.trans_le hD
    dsimp only [H]
    rw [Real.log_mul (Real.rpow_pos_of_pos hDpos _).ne' hDpos.ne',Real.log_rpow hDpos]
    change (1/2:ℝ)*Real.log (Real.exp B)+Real.log (Real.exp B) ≤ 2*B
    rw [Real.log_exp]
    linarith only [hB]
  have hKlog : Real.log K ≤ 3*B+A := by
    have hDpos : 0 < D := zero_lt_one.trans_le hD
    have h3 : (3:ℝ) ≤ Real.exp (2*B) := by linarith only [hB,Real.add_one_le_exp (2*B)]
    have hSum : D+2 ≤ Real.exp (3*B) := by
      calc
        _ ≤ 3*D := by linarith only [hD]
        _ ≤ Real.exp (2*B)*D := mul_le_mul_of_nonneg_right h3 hDpos.le
        _ = _ := by dsimp only [D]; rw [← Real.exp_add]; congr 1; ring
    dsimp only [K]
    rw [Real.log_mul (by positivity : D+2 ≠ 0) (Real.exp_ne_zero _),Real.log_exp]
    have hLog := Real.log_le_log (by positivity : 0<D+2) hSum
    rw [Real.log_exp] at hLog
    linarith only [hLog]
  have hCost : Real.log H+Real.log K+A+2 ≤ ((2:ℝ)^17+7)*B := by
    dsimp only [A] at hKlog ⊢
    norm_num at hKlog ⊢
    linarith only [hHlog,hKlog,hB]
  refine h.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hWeight := scaledWeight_le_orderEnvelope hH hK hA m
  have hId : (1 / (2:ℝ≥0∞)).toReal = (1/2:ℝ) := by norm_num
  simp only [hId,mul_one,one_mul]
  change H*weight m A K ≤ _
  refine hWeight.trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_right hCost (by positivity)).trans_eq (by dsimp only [B]; ring)

end ChaplyginBlowup.Acoustic
