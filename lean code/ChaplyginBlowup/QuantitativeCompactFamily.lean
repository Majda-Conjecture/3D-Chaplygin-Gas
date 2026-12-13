import ChaplyginBlowup.MaximalTime
import ChaplyginBlowup.Parameters

/-! Main-theorem assembly from the compact construction at one Mach number. -/

noncomputable section

open Set Filter
open scoped Topology ENNReal

namespace ChaplyginBlowup

/-- The later layers preserve the sequence of central peaks if their total
effect at each peak time is uniformly bounded. -/
theorem originBlowup_of_retained_peaks {u : Flow} {T : ℝ}
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Ioo 0 T) (hTime : Tendsto t atTop (𝓝 T))
    (v : ℕ → Flow) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) (B : ℝ)
    (hPeak : ∀ n, A n ≤ ‖curl ((v n).v (t n)) 0‖)
    (hTail : ∀ n, ‖curl ((v n).v (t n)) 0 - curl (u.v (t n)) 0‖ ≤ B) :
    OriginBlowup u T := by
  intro K _ a ha
  have hAfter : ∀ᶠ n in atTop, a < t n := hTime.eventually (Ioi_mem_nhds ha.2)
  have hAbove : ∀ᶠ n in atTop, K + B + 1 ≤ A n :=
    (tendsto_atTop.1 hA) (K + B + 1)
  obtain ⟨n,hn,hAn⟩ := (hAfter.and hAbove).exists
  let P := curl ((v n).v (t n)) 0
  let Q := curl (u.v (t n)) 0
  have hCompare : ‖P‖ ≤ ‖Q‖ + B := calc
    _ = ‖(P - Q) + Q‖ := congrArg norm (sub_add_cancel P Q).symm
    _ ≤ ‖P - Q‖ + ‖Q‖ := norm_add_le .. 
    _ ≤ B + ‖Q‖ := add_le_add (hTail n) le_rfl
    _ = _ := add_comm _ _
  have hPeak' : A n ≤ ‖P‖ := hPeak n
  exact ⟨t n,⟨hn,(ht n).2⟩,show K < ‖Q‖ by linarith⟩

/-- What remains to construct for Theorem 1.1 is a compact exact solution at
each sufficiently small Mach number, with a uniform initial data bound. -/
theorem quantitative_of_compact_family {s η B μ₀ : ℝ}
    (hη : 0 < η) (hB : 0 < B) (hμ₀ : 0 < μ₀)
    (construct : ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∃ (u : Flow) (T : ℝ), SolvesOn u T ∧ InitialDataConditions u.trace ∧
        dataSize s u.trace ≤ ENNReal.ofReal (B * μ ^ (1 / (1 + η))) ∧
        u.SobolevRegularity s T ∧ EndpointState u T ∧ OriginBlowup u T ∧ T ≤ μ⁻¹) :
    Quantitative s η := by
  obtain ⟨d,hd,hChoice⟩ := parameter_choice hB hμ₀ hη
  refine ⟨d⁻¹,inv_pos.mpr hd,fun ε hε hε₁ => ?_⟩
  let μ := d * ε ^ (1 + η)
  obtain ⟨hμ,hμ₁,hSmall,hInv⟩ := hChoice ε hε hε₁
  obtain ⟨u,T,hu,hd₀,hSize,hReg,hEnd,hBlow,hLife⟩ := construct μ hμ hμ₁
  have hSize' : dataSize s u.trace < ENNReal.ofReal ε :=
    (hSize.trans (ENNReal.ofReal_le_ofReal hSmall)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)).2 (half_lt_self hε))
  refine ⟨u.trace,u,T,⟨hd₀,hSize',maximalFrom_of_originBlowup rfl hu hBlow,
    hReg,gradientBlowup_of_origin hu hBlow,hBlow,hEnd⟩,?_⟩
  exact hLife.trans_eq hInv

end ChaplyginBlowup
