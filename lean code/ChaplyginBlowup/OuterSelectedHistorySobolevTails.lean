import ChaplyginBlowup.OuterExactLayerHistory
import ChaplyginBlowup.OuterInitialFourierBudget
import ChaplyginBlowup.OuterOldWindowSobolevTail

/-! On each closed preterminal window the actual velocity and sound updates
at any fixed Sobolev order have a summable tail of arbitrarily small norm. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- The restriction to the same physical window is taken before the time
supremum. Index j is the update from layer j to layer j+1. -/
def HasPreterminalSobolevTails {μ z K : ℝ} {q : ℕ → ℕ} {cost : ℕ → ℝ} (T : ℝ)
    (L : ∀ n, ExactOuterLayer μ z n)
    (step : ∀ n, ExactOuterLayerUpdate (q n) K (cost n) (L n) (L (n+1))) : Prop :=
  ∀ S ∈ Ico 0 T, ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∃ withinWindow : ∀ k, S ≤ (L (j+k)).target,
      let price (k : ℕ) := oldWindowSobolevCost (withinWindow k)
        (step (j+k)).velocity (step (j+k)).sound m
      m ≤ q j ∧ Summable price ∧ (∑' k, price k) ≤ 2*(outerLayerFrequency z j)⁻¹ ∧ (∑' k, price k) < ε

theorem preterminal_sobolev_tails_of_updates {μ z T K : ℝ} {q : ℕ → ℕ} {cost : ℕ → ℝ}
    (hz : 2 ≤ z) (L : ∀ n, ExactOuterLayer μ z n)
    (step : ∀ n, ExactOuterLayerUpdate (q n) K (cost n) (L n) (L (n+1)))
    (mono : Monotone (fun n => (L n).target)) (times : Tendsto (fun n => (L n).target) atTop (𝓝 T))
    (orders : Monotone q) (unbounded : Tendsto q atTop atTop) : HasPreterminalSobolevTails T L step := by
  intro S hS m ε hε
  have freq : Summable (fun n => (outerLayerFrequency z n)⁻¹) := by
    simpa only [Nat.zero_add] using (outerLayerFrequency_inverse_tail hz 0).1
  have small := freq.tendsto_atTop_zero.const_mul 2
  rw [mul_zero] at small
  filter_upwards [times.eventually (Ioi_mem_nhds hS.2),unbounded.eventually_ge_atTop m,
    small.eventually_lt_const hε] with j window order tail
  have withinWindow (k : ℕ) : S ≤ (L (j+k)).target := window.le.trans (mono (Nat.le_add_right j k))
  let price (k : ℕ) := oldWindowSobolevCost (withinWindow k) (step (j+k)).velocity (step (j+k)).sound m
  have bound (k : ℕ) : price k ≤ (outerLayerFrequency z (j+k))⁻¹ := by
    let s := step (j+k)
    have hm : m ≤ q (j+k) := order.trans (orders (Nat.le_add_right j k))
    refine le_trans ?_ s.historyBound
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    let r : Icc (0:ℝ) (L (j+k)).target := ⟨t,t.property.1,t.property.2.trans (withinWindow k)⟩
    change |spatialSobolevTraceSize s.velocity m r + spatialSobolevTraceSize s.sound m r| ≤ _
    have nonneg : 0 ≤ spatialSobolevTraceSize s.velocity m r + spatialSobolevTraceSize s.sound m r :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg nonneg]
    exact (add_le_add (spatialSobolevTraceSize_apply_mono _ r hm) (spatialSobolevTraceSize_apply_mono _ r hm)).trans
      ((Real.le_norm_self _).trans ((spatialSobolevTraceSize s.velocity (q (j+k))+
        spatialSobolevTraceSize s.sound (q (j+k))).norm_coe_le_norm r))
  have freqTail := (outerLayerFrequency_inverse_tail hz j).1
  have summable := Summable.of_nonneg_of_le (fun k => norm_nonneg _) bound freqTail
  have total := (summable.tsum_le_tsum bound freqTail).trans (outerLayerFrequency_inverse_tail_le_twice hz j)
  exact ⟨withinWindow,order,summable,total,total.trans_lt tail⟩

end ChaplyginBlowup.Acoustic
