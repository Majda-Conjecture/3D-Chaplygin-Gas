import ChaplyginBlowup.OuterUniformTailBudget
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm

/-! Section 6.5, `eq:round7-future-tail-explicit`. Index zero in the frequency
sequence pays for the change from the seed to the first exact layer. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem outerLayerFrequency_inverse_tail_le_twice {z : ℝ} (hz : 2 ≤ z) (j : ℕ) :
    (∑' k, (outerLayerFrequency z (j+k))⁻¹) ≤ 2*(outerLayerFrequency z j)⁻¹ := by
  have hScale : 2 ≤ outerFastScale z j := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      rw [outerFastScale]
      nlinarith only [ih,sq_nonneg (outerFastScale z j-2)]
  have hPow : 1 ≤ (outerFastScale z j)^(3/2:ℝ) :=
    Real.one_le_rpow (one_le_two.trans hScale) (by norm_num)
  have hf : 2 ≤ outerLayerFrequency z j := by
    unfold outerLayerFrequency
    linarith only [Real.add_one_le_exp ((outerFastScale z j)^(3/2:ℝ)),hPow]
  let a := (outerLayerFrequency z j)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (zero_le_two.trans hf)
  have hHalf : a ≤ 1/2 := by
    simpa only [a,one_div] using one_div_le_one_div_of_le (by norm_num : 0 < (2:ℝ)) hf
  apply (outerLayerFrequency_inverse_tail hz j).2.trans
  change a/(1-a) ≤ 2*a
  apply (div_le_iff₀ (by linarith only [hHalf])).2
  nlinarith only [mul_nonneg ha (show 0 ≤ 1-2*a by linarith only [hHalf])]

/-- Supremum on the *same* older slab of the sum of the ordinary velocity
and sound-speed Sobolev norms of one update. -/
def oldWindowSobolevCost {T S : ℝ} (hTS : T ≤ S)
    (V : List Space → Trace S (HilbertSpatialL2 Space))
    (C : List Space → Trace S (HilbertSpatialL2 ℝ)) (m : ℕ) : ℝ :=
  ‖(spatialSobolevTraceSize V m + spatialSobolevTraceSize C m).comp
    ⟨Set.inclusion (Icc_subset_Icc_right hTS),continuous_inclusion _⟩‖

/-- The one-step `H^m` bounds on increasing windows give the quantitative
future tail for every allowed order, with the seed window included. -/
theorem oldWindowSobolevCost_future_tail {z : ℝ} (hz : 2 ≤ z)
    (T : ℕ → ℝ) (hT : Monotone T) (q : ℕ → ℕ) (hq : Monotone q)
    (V : (n : ℕ) → List Space → Trace (T n) (HilbertSpatialL2 Space))
    (C : (n : ℕ) → List Space → Trace (T n) (HilbertSpatialL2 ℝ))
    (hStep : ∀ n m, m ≤ q n → ‖spatialSobolevTraceSize (V n) m +
      spatialSobolevTraceSize (C n) m‖ ≤ (outerLayerFrequency z n)⁻¹)
    (j m : ℕ) (hm : m ≤ q j) :
    let cost (k : ℕ) := oldWindowSobolevCost (hT (Nat.le_add_right j k)) (V (j+k)) (C (j+k)) m
    Summable cost ∧ (∑' k, cost k) ≤ (∑' k, (outerLayerFrequency z (j+k))⁻¹) ∧
      (∑' k, cost k) ≤ 2*(outerLayerFrequency z j)⁻¹ := by
  intro cost
  have hNon (k : ℕ) : 0 ≤ cost k := norm_nonneg _
  have hLe (k : ℕ) : cost k ≤ (outerLayerFrequency z (j+k))⁻¹ := by
    apply le_trans _ (hStep (j+k) m (hm.trans (hq (Nat.le_add_right j k))))
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    exact (spatialSobolevTraceSize (V (j+k)) m + spatialSobolevTraceSize (C (j+k)) m).norm_coe_le_norm _
  have hs := (outerLayerFrequency_inverse_tail hz j).1
  have hc := hs.of_nonneg_of_le hNon hLe
  have hTail := hc.tsum_le_tsum hLe hs
  exact ⟨hc,hTail,hTail.trans (outerLayerFrequency_inverse_tail_le_twice hz j)⟩

end ChaplyginBlowup.Acoustic
