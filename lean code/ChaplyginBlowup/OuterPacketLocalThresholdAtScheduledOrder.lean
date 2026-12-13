import ChaplyginBlowup.OuterManuscriptUniformFrequencySchedule

/-! The greatest-order schedule from §6.5 also pays an explicit threshold
stated at the positive parent's preceding local fast scale. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

/-- A single cost for each retained order pays the local thresholds from
every admissible earlier order. The original packet cost is preserved as
a lower bound before the finite maximum in `L(q)` is formed. -/
theorem exists_outerPacket_local_cost_of_finite_earlier_orders
    (q₀ : ℕ) (originalCost : ℕ → ℝ) {Ready : ℕ → ℕ → ℝ → Prop}
    (eventual : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v in atTop, Ready p q v) :
    ∃ Lpkt : ℕ → ℝ, ∀ q, max 1 (originalCost q) ≤ Lpkt q ∧
      ∀ p, q₀ ≤ p → p ≤ q → ∀ v, (Lpkt q)^2 ≤ v → Ready p q v := by
  have fixed (q : ℕ) : ∃ cost : ℝ, max 1 (originalCost q) ≤ cost ∧
      ∀ p, q₀ ≤ p → p ≤ q → ∀ v, cost^2 ≤ v → Ready p q v := by
    have jointly : ∀ᶠ v : ℝ in atTop, ∀ p ∈ Finset.Icc q₀ q, Ready p q v := by
      rw [eventually_all_finset]
      intro p hp
      obtain ⟨h₀,hq⟩ := Finset.mem_Icc.mp hp
      exact eventual q p h₀ hq
    obtain ⟨threshold,pays⟩ := eventually_atTop.mp jointly
    let cost := max (max 1 (originalCost q)) threshold
    have one : 1 ≤ cost := (le_max_left 1 (originalCost q)).trans (le_max_left _ _)
    refine ⟨cost,le_max_left _ _,?_⟩
    intro p hp hq v hv
    have lower : threshold ≤ v := (le_max_right _ _).trans
      ((le_self_pow₀ one (by decide : (2:ℕ) ≠ 0)).trans hv)
    exact pays v lower p (Finset.mem_Icc.mpr ⟨hp,hq⟩)
  choose Lpkt hLpkt using fixed
  exact ⟨Lpkt,hLpkt⟩

/-- Convert the cap at the active layer to the lagged local scale used by
the rebased finite-packet estimates. -/
theorem outerPacket_local_threshold_of_scheduled_order
    {z θ : ℝ} (hz : 1 ≤ z) (j q₀ q : ℕ)
    (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ)
    (hq : q₀ ≤ q) (hCq : 0 ≤ Cq q) (hPkt : 0 ≤ Lpkt q) (hForm : 0 ≤ Lform q)
    (hOrder : outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r q ≤
      Real.sqrt (Real.sqrt (outerFastScale z (j+1))))
    (hThreshold : θ ≤ (Lpkt q)^2) :
    θ ≤ outerFastScale z j := by
  have hscale (n : ℕ) : 0 ≤ outerFastScale z n := by
    cases n with
    | zero => exact zero_le_one.trans hz
    | succ n => exact sq_nonneg (outerFastScale z n)
  have cost := le_outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r hq (le_max_right q₀ q)
  have hC := mul_nonneg (show 0 ≤ (16:ℝ) by norm_num) (add_nonneg zero_le_one hCq)
  have hF := mul_nonneg (add_nonneg zero_le_one hForm)
    (pow_nonneg (add_nonneg (Nat.cast_nonneg (r q)) zero_le_one) 16)
  have low : Lpkt q ≤ outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r q := by
    linarith only [cost,hC,hF,Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) (r q)]
  have cap : Lpkt q ≤ Real.sqrt (outerFastScale z j) := by
    change outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r q ≤
      Real.sqrt (Real.sqrt ((outerFastScale z j)^2)) at hOrder
    rw [Real.sqrt_sq (hscale j)] at hOrder
    exact low.trans hOrder
  exact hThreshold.trans ((pow_le_pow_left₀ hPkt cap 2).trans_eq (Real.sq_sqrt (hscale j)))

/-- Pay a finite packet's local admissibility threshold at every layer
after choosing a single Mach number and the original greatest-order schedule.
The local result supplied to this theorem uses the threshold already charged
to that order's packet cost. -/
theorem eventually_outer_manuscript_local_admissibility
    {D : ℝ} (hD : 0 < D) (q₀ : ℕ)
    (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ)
    (hCq : ∀ q, 0 ≤ Cq q) (hPkt : ∀ q, 0 ≤ Lpkt q) (hForm : ∀ q, 0 ≤ Lform q)
    {Ready : ℕ → ℝ → Prop}
    (ready : ∀ q, q₀ ≤ q → ∀ v, (Lpkt q)^2 ≤ v → Ready q v) :
    let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      2 ≤ z ∧ ∃ q : ℕ → ℕ, Monotone q ∧ Tendsto q atTop atTop ∧
        (∀ n, let cap := Real.sqrt (Real.sqrt (outerFastScale z n))
          q₀ ≤ q n ∧ L (q n) ≤ cap ∧ ∀ p, q₀ ≤ p → L p ≤ cap → p ≤ q n) ∧
        ∀ j, Ready (q (j+1)) (outerFastScale z j) := by
  intro L
  have source := eventually_outerManuscript_uniform_frequency_schedule (Cseed := 0) (Cgeom := 0) (Ccost := 0)
    hD le_rfl le_rfl le_rfl zero_lt_one q₀ Cq Lpkt Lform r hCq hPkt hForm
  filter_upwards [source] with μ hMach
  intro z
  obtain ⟨hz,q,hMono,hLimit,orders⟩ := hMach
  refine ⟨hz,q,hMono,hLimit,fun n => ⟨(orders n).1,(orders n).2.1,(orders n).2.2.1⟩,?_⟩
  intro j
  obtain ⟨hq,hOrder,_,_⟩ := orders (j+1)
  exact ready (q (j+1)) hq (outerFastScale z j)
    (outerPacket_local_threshold_of_scheduled_order (one_le_two.trans hz) j q₀ (q (j+1)) Cq Lpkt Lform r
      hq (hCq _) (hPkt _) (hForm _) hOrder le_rfl)

end ChaplyginBlowup.Seed
