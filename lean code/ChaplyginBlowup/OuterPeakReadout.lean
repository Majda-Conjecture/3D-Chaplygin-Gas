import ChaplyginBlowup.OuterPeakTail

/-! Reference for the left-neighborhood argument:
Alpöge–Buckmaster, fluid_lean/euler-blowup, EulerBlowup/S7/Readout.lean,
readout_vorticity, d0124689230b58b4f86e7b90ac59de06404b3b6b (Apache-2.0).
The peak and its tail here concern the actual three-dimensional Chaplygin flow. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup

theorem retained_origin_peak_of_summable_curl_increments {u : Flow}
    (t : ℕ → ℝ) (v : ℕ → Flow) (A b : ℕ → ℝ) (hB : Summable b)
    (hPeak : ∀ n, A n ≤ ‖curl ((v n).v (t n)) 0‖)
    (hLimit : ∀ n, Tendsto (fun k => curl ((v (n+k)).v (t n)) 0)
      atTop (𝓝 (curl (u.v (t n)) 0)))
    (hDiff : ∀ n k, ‖curl ((v (n+k)).v (t n)) 0 -
      curl ((v (n+(k+1))).v (t n)) 0‖ ≤ b (n+k)) :
    ∀ n, A n-(∑' k, b (n+k)) ≤ ‖curl (u.v (t n)) 0‖ := by
  intro n
  let q (k : ℕ) := curl ((v (n+k)).v (t n)) 0
  let z := curl (u.v (t n)) 0
  have hs := hB.comp_injective (add_right_injective n)
  have hp := dist_le_tsum_of_dist_le_of_tendsto₀ (f := q) (fun k => b (n+k))
    (fun k => by simpa [dist_eq_norm,q,Nat.succ_eq_add_one] using hDiff n k) hs (hLimit n)
  have h₀ : ‖q 0‖ ≤ ‖z‖+(∑' k, b (n+k)) := calc
    _ = ‖(q 0-z)+z‖ := congrArg norm (sub_add_cancel _ _).symm
    _ ≤ ‖q 0-z‖+‖z‖ := norm_add_le ..
    _ ≤ (∑' k, b (n+k))+‖z‖ := add_le_add (by simpa only [dist_eq_norm,z] using hp) le_rfl
    _ = _ := add_comm _ _
  have hPeak' : A n ≤ ‖q 0‖ := by simpa only [q,Nat.add_zero] using hPeak n
  exact (sub_le_iff_le_add).2 (hPeak'.trans h₀)

theorem originBlowup_of_left_peak_sequence {u : Flow} {T : ℝ}
    (t : ℕ → ℝ) (ht : ∀ n, t n < T) (hTime : Tendsto t atTop (𝓝 T))
    (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) {B : ℝ}
    (hPeak : ∀ n, A n-B ≤ ‖curl (u.v (t n)) 0‖) :
    OriginBlowup u T := by
  have htLeft : Tendsto t atTop (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.2 ⟨hTime,Eventually.of_forall ht⟩
  intro K _ a ha
  have hseq : ∀ᶠ n in atTop, K < ‖curl (u.v (t n)) 0‖ := by
    filter_upwards [(tendsto_atTop.1 hA) (K+B+1)] with n hn
    linarith only [hn,hPeak n]
  have hfreq : ∃ᶠ s in 𝓝[<] T, K < ‖curl (u.v s) 0‖ :=
    htLeft.frequently (p := fun s : ℝ => K < ‖curl (u.v s) 0‖) hseq.frequently
  have hI : Ioo a T ∈ 𝓝[<] T := by
    change Ioi a ∩ Iio T ∈ 𝓝[Iio T] T
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha.2)) self_mem_nhdsWithin
  exact (hfreq.and_eventually hI).exists.imp (fun s hs => ⟨hs.2,hs.1⟩)

theorem originBlowup_of_summable_curl_peak_tail {u : Flow} {T : ℝ}
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Ioo 0 T) (hTime : Tendsto t atTop (𝓝 T))
    (v : ℕ → Flow) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    (b : ℕ → ℝ) (hB : Summable b) (hb : ∀ k, 0 ≤ b k)
    (hPeak : ∀ n, A n ≤ ‖curl ((v n).v (t n)) 0‖)
    (hLimit : ∀ n, Tendsto (fun k => curl ((v (n+k)).v (t n)) 0)
      atTop (𝓝 (curl (u.v (t n)) 0)))
    (hDiff : ∀ n k, ‖curl ((v (n+k)).v (t n)) 0 -
      curl ((v (n+(k+1))).v (t n)) 0‖ ≤ b (n+k)) :
    OriginBlowup u T := by
  apply originBlowup_of_left_peak_sequence t (fun n => (ht n).2) hTime A hA (B := ∑' k, b k)
  intro n
  have hTail : (∑' k, b (n+k)) ≤ ∑' k, b k := by
    have h := hB.sum_add_tsum_nat_add n
    rw [show (fun k => b (n+k)) = fun k => b (k+n) from funext fun k => congrArg b (Nat.add_comm ..)]
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hb k)).trans_eq h
  exact (sub_le_sub_left hTail _).trans
    (retained_origin_peak_of_summable_curl_increments t v A b hB hPeak hLimit hDiff n)

end ChaplyginBlowup
