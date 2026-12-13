import ChaplyginBlowup.OuterScaleWidths
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Floor.Semiring

/-! Growth of the differentiability orders in the actual outer iteration. -/

noncomputable section

open Filter
open scoped Topology

namespace ChaplyginBlowup

private theorem outerFastScale_ge_index {z₀ : ℝ} (hz₀ : 2 ≤ z₀) (n : ℕ) :
    (n:ℝ) + 2 ≤ outerFastScale z₀ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_add,outerFastScale] using hz₀
  | succ n hn =>
    rw [outerFastScale,Nat.cast_succ]
    have hz : 2 ≤ outerFastScale z₀ n := by
      exact (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans hn
    nlinarith only [hn,hz,mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ outerFastScale z₀ n)]

private theorem outerFastScale_mono {z₀ : ℝ} (hz₀ : 2 ≤ z₀) :
    Monotone (outerFastScale z₀) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := outerFastScale_ge_index hz₀ n
  rw [outerFastScale]
  have hh : 1 ≤ outerFastScale z₀ n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith only [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hh)]

/-- The logarithms of the peak amplitudes tend to infinity at fixed Mach number. -/
theorem outerFastScale_tendsto {z₀ : ℝ} (hz₀ : 2 ≤ z₀) :
    Tendsto (outerFastScale z₀) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨N,hN⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop N] with n hn
  calc
    b ≤ (N:ℝ) := hN
    _ ≤ (n:ℝ) := Nat.cast_le.mpr hn
    _ ≤ (n:ℝ)+2 := by linarith
    _ ≤ _ := outerFastScale_ge_index hz₀ n

/-- Section 6.5 uses the greatest admissible order at each layer. The
unbounded scale permits every fixed finite order eventually. -/
theorem exists_outerDerivativeSchedule {z₀ : ℝ} (hz₀ : 2 ≤ z₀)
    (q₀ : ℕ) (L : ℕ → ℝ) (hL : ∀ q : ℕ, (q:ℝ) ≤ L q)
    (hStart : L q₀ ≤ Real.sqrt (Real.sqrt z₀)) :
    let b (n : ℕ) := Real.sqrt (Real.sqrt (outerFastScale z₀ n))
    ∃ q : ℕ → ℕ, Monotone q ∧ Tendsto q atTop atTop ∧
      ∀ n, q₀ ≤ q n ∧ L (q n) ≤ b n ∧
        ∀ r, q₀ ≤ r → L r ≤ b n → r ≤ q n := by
  classical
  intro b
  have hb : Monotone b := fun _ _ h => Real.sqrt_le_sqrt
    (Real.sqrt_le_sqrt (outerFastScale_mono hz₀ h))
  have hbInf : Tendsto b atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (outerFastScale_tendsto hz₀))
  let P (n r : ℕ) := q₀ ≤ r ∧ L r ≤ b n
  let q (n : ℕ) := Nat.findGreatest (P n) ⌊b n⌋₊
  have hMax (n r : ℕ) (hr : P n r) : r ≤ q n :=
    Nat.le_findGreatest (Nat.le_floor ((hL r).trans hr.2)) hr
  have hq (n : ℕ) : P n (q n) := by
    have h : L q₀ ≤ b n := hStart.trans (hb (Nat.zero_le n))
    exact Nat.findGreatest_spec (Nat.le_floor ((hL q₀).trans h)) ⟨le_rfl,h⟩
  refine ⟨q,fun n m hnm => hMax m (q n) ⟨(hq n).1,(hq n).2.trans (hb hnm)⟩,
    ?_,fun n => ⟨(hq n).1,(hq n).2,fun r hr hr' => hMax n r ⟨hr,hr'⟩⟩⟩
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [tendsto_atTop.1 hbInf (L (max q₀ r))] with n hn
  exact (le_max_right q₀ r).trans (hMax n (max q₀ r) ⟨le_max_left q₀ r,hn⟩)

end ChaplyginBlowup
