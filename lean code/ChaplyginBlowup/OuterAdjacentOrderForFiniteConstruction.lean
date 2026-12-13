import ChaplyginBlowup.OuterAdjacentOrderLocalAdmissibility
import ChaplyginBlowup.OuterMachDerivativeSchedule

/-! The actual adjacent-order thresholds are paid by the canonical order
already used to state the fixed-Mach finite construction. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

/-- The adjacent-order preparation applies to the two actual canonical
orders of every layer after one initial Mach choice. The same cost function
can be passed to the finite-history constructor. -/
theorem exists_outer_admissibility_at_canonical_adjacent_orders
    {D initial : ℝ} (hD : 0 < D) (q₀ : ℕ)
    (Cq originalCost Lform : ℕ → ℝ) (r : ℕ → ℕ)
    (hCq : ∀ q, 0 ≤ Cq q) (hForm : ∀ q, 0 ≤ Lform q)
    {Ready : ℕ → ℕ → ℝ → Prop}
    (pair : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v in atTop, Ready p q v) :
    ∃ Lpkt : ℕ → ℝ, (∀ q, max 1 (originalCost q) ≤ Lpkt q) ∧
      let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
      (∀ q : ℕ, (q:ℝ) ≤ L q) ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4:ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        initial ≤ z ∧ 2 ≤ z ∧ L q₀ ≤ Real.sqrt (Real.sqrt z) ∧
          ∀ j, Ready (q j) (q (j+1)) (outerFastScale z j) := by
  obtain ⟨Lpkt,hOriginal,admitted⟩ :=
    exists_outer_manuscript_adjacent_order_admissibility hD q₀ Cq originalCost Lform r hCq hForm pair
  let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
  have hL : ∀ q : ℕ, (q:ℝ) ≤ L q := le_outerManuscriptFiniteOrderCost_order q₀ Cq Lpkt Lform r
    hCq (fun q => zero_le_one.trans ((le_max_left _ _).trans (hOriginal q))) hForm
  refine ⟨Lpkt,hOriginal,hL,?_⟩
  filter_upwards [admitted] with μ paid
  intro z q
  obtain ⟨hInitial,hz,orders,_,_,greatest,hReady⟩ := paid
  have hStart : L q₀ ≤ Real.sqrt (Real.sqrt z) :=
    (outerManuscriptFiniteOrderCost_mono q₀ Cq Lpkt Lform r (greatest 0).1).trans (greatest 0).2.1
  have canonical := (outerManuscriptDerivativeOrder_spec hz q₀ L hL hStart).2.2
  have same (j : ℕ) : orders j = q j :=
    le_antisymm ((canonical j).2.2 _ (greatest j).1 (greatest j).2.1)
      ((greatest j).2.2 _ (canonical j).1 (canonical j).2.1)
  exact ⟨hInitial,hz,hStart,fun j => by simpa only [same] using hReady j⟩

/-- The same finite maximum can also charge the first packet's local
threshold. Its retained order is the canonical order at index zero, while
positive packets use the two adjacent orders on that same Mach clock. -/
theorem exists_outer_admissibility_including_initial_order
    {D initial : ℝ} (hD : 0 < D) (q₀ : ℕ)
    (Cq originalCost Lform : ℕ → ℝ) (r : ℕ → ℕ)
    (hCq : ∀ q, 0 ≤ Cq q) (hForm : ∀ q, 0 ≤ Lform q)
    {Base : ℕ → ℝ → Prop} {Ready : ℕ → ℕ → ℝ → Prop}
    (base : ∀ q, q₀ ≤ q → ∀ᶠ v in atTop, Base q v)
    (pair : ∀ q p, q₀ ≤ p → p ≤ q → ∀ᶠ v in atTop, Ready p q v) :
    ∃ Lpkt : ℕ → ℝ, (∀ q, max 1 (originalCost q) ≤ Lpkt q) ∧
      let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r
      (∀ q : ℕ, (q:ℝ) ≤ L q) ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4:ℝ)
        let q := outerManuscriptDerivativeOrder z q₀ L
        initial ≤ z ∧ 2 ≤ z ∧ L q₀ ≤ Real.sqrt (Real.sqrt z) ∧
          Base (q 0) z ∧ ∀ j, Ready (q j) (q (j+1)) (outerFastScale z j) := by
  obtain ⟨Lpkt,hOriginal,hL,admitted⟩ := exists_outer_admissibility_at_canonical_adjacent_orders
    (initial := initial) hD q₀ Cq originalCost Lform r hCq hForm
    (Ready := fun p q v => Base p v ∧ Ready p q v)
    (fun q p hp hpq => (base p hp).and (pair q p hp hpq))
  refine ⟨Lpkt,hOriginal,hL,?_⟩
  filter_upwards [admitted] with μ paid
  intro z q
  obtain ⟨hInitial,hz,hStart,hReady⟩ := paid
  exact ⟨hInitial,hz,hStart,(hReady 0).1,fun j => (hReady j).2⟩

end ChaplyginBlowup.Seed
