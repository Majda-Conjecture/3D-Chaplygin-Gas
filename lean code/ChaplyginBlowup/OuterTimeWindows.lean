import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! The time intervals in Section 6.5 from the actual dyadic bound on their widths.
Here index n is the increment from the nth to the (n+1)st target time. -/

open Filter
open scoped Topology

namespace ChaplyginBlowup

private theorem outer_width_le_geometric (d : ℕ → ℝ)
    (hD : ∀ n, d (n+1) ≤ d n/2) (n k : ℕ) :
    d (n+k) ≤ d n * (1/2:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [← Nat.add_assoc, pow_succ]
    calc
      _ ≤ d (n+k)/2 := hD (n+k)
      _ ≤ _ := by linarith

set_option maxHeartbeats 2300000 in
/-- The increasing target times converge to a finite positive time, and
each solution window covers that limit while fitting within its predecessor. -/
theorem outer_times_of_dyadic_widths
    (d Δ : ℕ → ℝ) (hD : ∀ n, 0 < d n)
    (hRat : ∀ n, d (n+1) ≤ d n/2)
    (hWidth : ∀ n, d n/2 ≤ Δ n ∧ Δ n ≤ 2*d n) :
    let τ (j : ℕ) := ∑ n ∈ Finset.range j, Δ n
    let S (j : ℕ) := τ j+6*d j
    let T := ∑' n, Δ n
    Summable Δ ∧ StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧ d 0/2 ≤ T ∧ T < 6*d 0 ∧
      (∀ j, τ j < T ∧ T-τ j ≤ 4*d j ∧ T < S j) ∧
      (∀ j, S (j+1) < S j) := by
  intro τ S T
  have hΔ (n : ℕ) : 0 < Δ n := (half_pos (hD n)).trans_le (hWidth n).1
  have hGeom (n : ℕ) : Summable (fun k : ℕ => (2*d n)*(1/2:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (2*d n)
  have hBound (n k : ℕ) : Δ (n+k) ≤ (2*d n)*(1/2:ℝ)^k := calc
    _ ≤ 2*d (n+k) := (hWidth (n+k)).2
    _ ≤ 2*(d n*(1/2:ℝ)^k) := mul_le_mul_of_nonneg_left (outer_width_le_geometric d hRat n k) (by norm_num)
    _ = _ := by ring
  have hSum (n : ℕ) : Summable (fun k => Δ (n+k)) :=
    Summable.of_nonneg_of_le (fun k => (hΔ (n+k)).le) (hBound n) (hGeom n)
  have hTotal : Summable Δ := by simpa only [zero_add] using hSum 0
  have hm (n : ℕ) : T = τ n + ∑' k, Δ (n+k) := by
    simpa only [Nat.add_comm] using (hTotal.sum_add_tsum_nat_add n).symm
  have hTail (n : ℕ) : T-τ n ≤ 4*d n := by
    rw [hm n,add_sub_cancel_left]
    have hv := (hSum n).tsum_le_tsum (hBound n) (hGeom n)
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)] at hv
    norm_num at hv
    linarith
  have hPositiveTail (n : ℕ) : Δ n ≤ ∑' k, Δ (n+k) := by
    simpa only [add_zero] using (hSum n).le_tsum 0 (fun k _ => (hΔ (n+k)).le)
  have hInit : d 0/2 ≤ T := (hWidth 0).1.trans (hTotal.le_tsum 0 (fun k _ => (hΔ k).le))
  have hZero : τ 0 = 0 := Finset.sum_range_zero ..
  have hUpper : T < 6*d 0 := by
    have hv := hTail 0
    rw [hZero,sub_zero] at hv
    linarith [hD 0]
  have hStep (n : ℕ) : τ (n+1) = τ n+Δ n := Finset.sum_range_succ Δ n
  have hMono : StrictMono τ :=
    strictMono_nat_of_lt_succ (fun n => (lt_add_of_pos_right (τ n) (hΔ n)).trans_eq (hStep n).symm)
  refine ⟨hTotal,hMono,hTotal.hasSum.tendsto_sum_nat,hInit,hUpper,fun n => ?_,fun n => ?_⟩
  · have hf := hPositiveTail n
    have hg := (hΔ n).trans_le hf
    refine ⟨?_,hTail n,?_⟩
    · rw [hm n]
      exact lt_add_of_pos_right _ hg
    · have hv := hTail n
      change T < τ n+6*d n
      linarith [hD n]
  · change τ (n+1)+6*d (n+1) < τ n+6*d n
    rw [hStep n]
    linarith [(hWidth n).2,hRat n,hD n]

end ChaplyginBlowup
