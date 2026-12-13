import ChaplyginBlowup.OuterUniformTailBudget
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The common Mach threshold pays the radial moments in Section 6.5
before any particular sequence of exact layers has been chosen. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

/-- Sum the radial cost with the time factor from the full physical slab.
The same threshold works for every (T le mu^{-1}). -/
theorem eventually_outer_weighted_radialCost_sum_at_mach
    {D K δ : ℝ} (hD : 0 < D) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ T : ℝ, 0 ≤ T → T ≤ μ⁻¹ →
        let cost (n : ℕ) := (1+T^(3/4:ℝ))*K*Real.exp (-(1/2:ℝ)*outerFastScale z n)
        Summable cost ∧ (∑' n, cost n) < δ*μ^2 := by
  have tail := eventually_outer_exponential_tail_polynomial_budget
    (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1/2)
    (div_pos hδ (mul_pos zero_lt_two hK)) (3*D)
  have scale := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  filter_upwards [scale.eventually tail, Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)]
    with μ hTail hμ
  intro z T hT hTμ cost
  let e (n : ℕ) := Real.exp (-(1/2:ℝ)*outerFastScale z n)
  have he : Summable e := hTail.1
  have hPow : (μ^(-1/D))^(3*D) = (μ^3)⁻¹ := by
    rw [← Real.rpow_mul hμ.1.le,
      show (-1/D)*(3*D) = -(3:ℝ) by field_simp [hD.ne'],
      Real.rpow_neg hμ.1.le, Real.rpow_ofNat]
  have hSmall : (∑' n, e n) < (δ/(2*K))*μ^3 := by
    have h := hTail.2
    change (μ^(-1/D))^(3*D)*(∑' n, e n) < δ/(2*K) at h
    rw [hPow,mul_comm ((μ^3)⁻¹),← div_eq_mul_inv] at h
    exact (div_lt_iff₀ (pow_pos hμ.1 _)).mp h
  have hInv : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ.1).2 hμ.2
  have hTime : T^(3/4:ℝ) ≤ μ⁻¹ :=
    (Real.rpow_le_rpow hT hTμ (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le hInv (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
  have hFactor : (1+T^(3/4:ℝ))*K ≤ 2*μ⁻¹*K := by
    refine mul_le_mul_of_nonneg_right ?_ hK.le
    simpa only [two_mul] using add_le_add hInv hTime
  have hE : 0 ≤ ∑' n, e n := tsum_nonneg fun _ => Real.exp_nonneg _
  refine ⟨he.mul_left _,?_⟩
  change (∑' n, ((1+T^(3/4:ℝ))*K)*e n) < _
  rw [tsum_mul_left]
  calc
    _ ≤ (2*μ⁻¹*K)*(∑' n, e n) := mul_le_mul_of_nonneg_right hFactor hE
    _ < (2*μ⁻¹*K)*((δ/(2*K))*μ^3) :=
      mul_lt_mul_of_pos_left hSmall (mul_pos (mul_pos zero_lt_two (inv_pos.mpr hμ.1)) hK)
    _ = _ := by field_simp [hμ.1.ne',hK.ne']

/-- Apply the same uniform sum to the actual radial envelopes of the
successive increments. -/
theorem eventually_outer_weighted_radial_envelopes_at_mach
    {D K δ : ℝ} (hD : 0 < D) (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ T : ℝ, 0 ≤ T → T ≤ μ⁻¹ →
        ∀ b : ℕ → ℝ → ℝ,
          let ν := (volume : Measure ℝ).restrict (Ioi 0)
          let budget (n : ℕ) := eLpNorm (b n) 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm (b n) 4 ν
          (∀ n, budget n ≤ ENNReal.ofReal
            ((1+T^(3/4:ℝ))*K*Real.exp (-(1/2:ℝ)*outerFastScale z n))) →
          (∑' n, budget n) ≤ ENNReal.ofReal (δ*μ^2) := by
  filter_upwards [eventually_outer_weighted_radialCost_sum_at_mach hD hK hδ]
    with μ hSum
  intro z T hT hTμ b ν budget hBudget
  obtain ⟨hSummable,hTotal⟩ := hSum T hT hTμ
  have hPos (n : ℕ) :
      0 ≤ (1+T^(3/4:ℝ))*K*Real.exp (-(1/2:ℝ)*outerFastScale z n) :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg hT _)) hK.le) (Real.exp_nonneg _)
  exact (ENNReal.tsum_le_tsum hBudget).trans
    ((ENNReal.ofReal_tsum_of_nonneg hPos hSummable).symm.le.trans (ENNReal.ofReal_le_ofReal hTotal.le))

end ChaplyginBlowup.Acoustic
