import ChaplyginBlowup.QuantitativeCompactFamily
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The summable later changes transfer the central peaks to the same
limiting velocity. Only the old time at each peak is used. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup

theorem originBlowup_of_summable_curl_increments {u : Flow} {T : ℝ}
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Ioo 0 T) (hTime : Tendsto t atTop (𝓝 T))
    (v : ℕ → Flow) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    (b : ℕ → ℝ) (hB : Summable b) (hb : ∀ k, 0 ≤ b k)
    (hPeak : ∀ n, A n ≤ ‖curl ((v n).v (t n)) 0‖)
    (hLimit : ∀ n, Tendsto (fun k => curl ((v (n+k)).v (t n)) 0)
      atTop (𝓝 (curl (u.v (t n)) 0)))
    (hDiff : ∀ n k, ‖curl ((v (n+k)).v (t n)) 0 -
      curl ((v (n+(k+1))).v (t n)) 0‖ ≤ b (n+k)) :
    OriginBlowup u T := by
  apply originBlowup_of_retained_peaks t ht hTime v A hA (∑' k, b k) hPeak
  intro n
  let q (k : ℕ) := curl ((v (n+k)).v (t n)) 0
  have hSum : Summable (fun k => b (n+k)) := hB.comp_injective (add_right_injective n)
  have hCost := dist_le_tsum_of_dist_le_of_tendsto₀ (f := q) (fun k => b (n+k))
    (fun k => by simpa [dist_eq_norm,q,Nat.succ_eq_add_one] using hDiff n k) hSum (hLimit n)
  have hTail : (∑' k, b (n+k)) ≤ ∑' k, b k := by
    have h := hB.sum_add_tsum_nat_add n
    rw [show (fun k => b (n+k)) = fun k => b (k+n) from funext fun k => congrArg b (Nat.add_comm ..)]
    calc
      _ ≤ (∑ k ∈ Finset.range n, b k) + ∑' k, b (k+n) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hb k)
      _ = _ := h
  simpa only [q,Nat.add_zero,dist_eq_norm] using hCost.trans hTail

end ChaplyginBlowup
