import ChaplyginBlowup.OuterPacketJointArrayBudget
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat

/-! The finite maximum in the manuscript derivative schedule pays the
same costs for every earlier retained order of the fixed Mach construction. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

private def finiteOrderCostTerm (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ) (p : ℕ) : ℝ :=
  (p:ℝ)+16*(1+Cq p)+Lpkt p+(1+Lform p)*((r p:ℝ)+(1:ℝ))^16+(r p:ℝ)

/-- Formula (5787–5810) for the common budget at retained order `q`.
`Lpkt q` is evaluated at the truncation already fixed for `q`, and `r q`
is the order after the fixed derivative shifts. -/
def outerManuscriptFiniteOrderCost (q₀ : ℕ) (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ) (q : ℕ) : ℝ :=
  ↑⌈(Icc q₀ (max q₀ q)).sup' ⟨q₀,mem_Icc.mpr ⟨le_rfl,le_max_left _ _⟩⟩
    (finiteOrderCostTerm Cq Lpkt Lform r)⌉₊

/-- Increasing a retained order only enlarges the finite maximum. -/
theorem outerManuscriptFiniteOrderCost_mono (q₀ : ℕ) (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ) :
    Monotone (outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r) := by
  intro p q hpq
  unfold outerManuscriptFiniteOrderCost
  apply Nat.cast_le.mpr
  apply Nat.ceil_mono
  apply sup'_le
  intro k hk
  exact le_sup' (finiteOrderCostTerm Cq Lpkt Lform r)
    (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans (max_le_max_left q₀ hpq)⟩)

/-- The exact sum underneath the maximum is paid for each earlier eligible
retained order, including all shifts and the Newton constant. -/
theorem le_outerManuscriptFiniteOrderCost (q₀ : ℕ) (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ)
    {p q : ℕ} (hp₀ : q₀ ≤ p) (hpq : p ≤ max q₀ q) :
    (p:ℝ)+16*(1+Cq p)+Lpkt p+(1+Lform p)*((r p:ℝ)+(1:ℝ))^16+(r p:ℝ) ≤
      outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r q := by
  unfold outerManuscriptFiniteOrderCost
  exact (le_sup' (finiteOrderCostTerm Cq Lpkt Lform r)
    (mem_Icc.mpr ⟨hp₀,hpq⟩)).trans (Nat.le_ceil _)

/-- This budget can be used with the existing greatest admissible order
schedule, including outside the eligible range where the proof only
uses the lower bound by the input order. -/
theorem le_outerManuscriptFiniteOrderCost_order (q₀ : ℕ) (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ)
    (hC : ∀ q, 0 ≤ Cq q) (hPkt : ∀ q, 0 ≤ Lpkt q) (hForm : ∀ q, 0 ≤ Lform q) (q : ℕ) :
    (q:ℝ) ≤ outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r q := by
  let p := max q₀ q
  have hp : (q:ℝ) ≤ (p:ℝ) := by exact_mod_cast le_max_right q₀ q
  have hCp := hC p
  have hPp := hPkt p
  have hFp := hForm p
  have hCost := le_outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r (q := q) (p := p)
    (le_max_left _ _) le_rfl
  refine hp.trans (le_trans ?_ hCost)
  linarith only [mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (add_nonneg zero_le_one hCp),
    hPp,mul_nonneg (add_nonneg zero_le_one hFp)
      (pow_nonneg (add_nonneg (Nat.cast_nonneg (r p)) zero_le_one) 16),Nat.cast_nonneg (α := ℝ) (r p)]

/-- Insert the manuscript's finite cost into the existing common history
and Newton frequency bound. Both inputs are paid before the frequency. -/
theorem outer_packet_joint_budget_of_manuscriptFiniteOrderCost {C M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) {z : ℝ} (hz : 1 ≤ z) (j q₀ q : ℕ)
    (Cq Lpkt Lform : ℕ → ℝ) (r : ℕ → ℕ) (hq : q₀ ≤ q)
    (hCq : 0 ≤ Cq q) (hPkt : 0 ≤ Lpkt q) (hForm : 0 ≤ Lform q)
    {Lhist Ξ : ℝ} (hΞ : 0 ≤ Ξ) (hHist : Lhist ≤ Lpkt q)
    (hSchedule : outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r q ≤
      Real.sqrt (Real.sqrt (outerFastScale z j))) :
    let y := (outerFastScale z j)^2
    Ξ ≤ M*(1+2*y^(7/16:ℝ)+C*Real.log (z^4)+16*y^(1/2:ℝ)) →
    (q:ℝ) ≤ y^(1/8:ℝ) ∧ max (Lpkt q/4) Lhist*Ξ ≤ (M*(19+4*C))*y^(5/8:ℝ) := by
  let L := outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r q
  have hq₀ := le_outerManuscriptFiniteOrderCost q₀ Cq Lpkt Lform r hq (le_max_right q₀ q)
  have h1 := mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (add_nonneg zero_le_one hCq)
  have h2 := mul_nonneg (add_nonneg zero_le_one hForm)
    (pow_nonneg (add_nonneg (Nat.cast_nonneg (r q)) zero_le_one) 16)
  have h3 : (0:ℝ) ≤ (r q:ℝ) := Nat.cast_nonneg _
  have hOrder : (q:ℝ) ≤ L := by dsimp only [L]; linarith only [hq₀,h1,h2,h3,hPkt]
  have hPktL : Lpkt q ≤ L := by dsimp only [L]; linarith only [hq₀,h1,h2,h3,Nat.cast_nonneg (α := ℝ) q]
  have hQuarter : Lpkt q/4 ≤ L := (by linarith only [hPkt] : Lpkt q/4 ≤ Lpkt q).trans hPktL
  exact outer_packet_joint_budget_of_scheduled_order hC hM hz j q hΞ hOrder hQuarter (hHist.trans hPktL) hSchedule

end ChaplyginBlowup.Seed
