import ChaplyginBlowup.OuterPacketLocalThresholdAtScheduledOrder

/-! The actual old-layer order and the next retained order use the same
greatest-order schedule and one initial choice of Mach number. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

/-- For each current retained order, pay the local existence threshold for
every earlier order that can occur in an adjacent update. The original
finite maximum defines both orders, and the initial scale bound does not
depend on the layer index or the retained orders. -/
theorem exists_outer_manuscript_adjacent_order_admissibility
    {D initial : ℝ} (hD : 0 < D) (q₀ : ℕ)
    (Cq originalCost Lform : ℕ → ℝ) (r : ℕ → ℕ)
    (hCq : ∀ q, 0 ≤ Cq q) (hForm : ∀ q, 0 ≤ Lform q)
    {Ready : ℕ → ℕ → ℝ → Prop}
    (pair : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v in atTop, Ready p q v) :
    ∃ Lpkt : ℕ → ℝ, (∀ q, max 1 (originalCost q) ≤ Lpkt q) ∧
      let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4:ℝ)
        initial ≤ z ∧ 2 ≤ z ∧ ∃ q : ℕ → ℕ, Monotone q ∧ Tendsto q atTop atTop ∧
          (∀ n, let cap := Real.sqrt (Real.sqrt (outerFastScale z n))
            q₀ ≤ q n ∧ L (q n) ≤ cap ∧ ∀ p, q₀ ≤ p → L p ≤ cap → p ≤ q n) ∧
          ∀ j, Ready (q j) (q (j+1)) (outerFastScale z j) := by
  obtain ⟨Lpkt,charges⟩ := exists_outerPacket_local_cost_of_finite_earlier_orders q₀ originalCost pair
  have hLpkt (q : ℕ) : 0 ≤ Lpkt q :=
    (zero_le_one.trans (le_max_left 1 (originalCost q))).trans (charges q).1
  refine ⟨Lpkt,fun q => (charges q).1,?_⟩
  intro L
  have admitted := eventually_outer_manuscript_local_admissibility hD q₀ Cq Lpkt Lform r hCq hLpkt hForm
    (Ready := fun q v => ∀ p, q₀ ≤ p → p ≤ q → Ready p q v)
    (fun q _ v cost p hp hpq => (charges q).2 p hp hpq v cost)
  have hMach := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hMach
  filter_upwards [admitted,grow.eventually (eventually_ge_atTop initial)] with μ chosen paid
  intro z
  obtain ⟨hz,q,mono,limit,order,localReady⟩ := chosen
  refine ⟨paid,hz,q,mono,limit,order,?_⟩
  intro j
  exact localReady j (q j) (order j).1 (mono (Nat.le_succ j))

end ChaplyginBlowup.Seed
