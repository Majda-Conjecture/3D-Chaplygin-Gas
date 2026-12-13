import ChaplyginBlowup.OuterPacketQuarterFrequencyBudget
import ChaplyginBlowup.OuterSeedMachParameters

/-! The quarter-frequency allowance absorbs the fixed inverse Mach
factor simultaneously at every outer layer. In particular it pays the
physical time when the slow window has length at most one. -/

noncomputable section

open Filter Set
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

theorem eventually_outer_quarter_frequency_pays_mach_and_fixed_cost
    {D η : ℝ} (hD : 0 < D) (hη : 0 < η) (C : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      ∀ n : ℕ,
        let Y := Real.exp ((outerFastScale z n)^(3/2:ℝ)/4)
        let f := outerLayerFrequency z n
        μ⁻¹ ≤ Y ∧ 1 ≤ Y ∧ Y^4 = f ∧ 12/f ≤ η ∧ 8/Y ≤ η ∧
          Real.exp (C*outerFastScale z n) ≤ Y := by
  let A := max (4*D) C
  obtain ⟨z₀,hz₀,quarter⟩ := exists_outer_packet_quarter_frequency_budget A η hη
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  filter_upwards [self_mem_nhdsWithin,hZ.eventually (eventually_ge_atTop z₀)] with μ hμ large
  intro X z n Y f
  have hμ₀ : 0 < μ := hμ
  have hz : z₀ ≤ z := large
  have hz₁ : 1 ≤ z := one_le_two.trans (hz₀.trans hz)
  have hzpos := zero_lt_one.trans_le hz₁
  have steps : ∀ j : ℕ, z ≤ outerFastScale z j := by
    intro j
    induction j with
    | zero => rfl
    | succ j hj =>
      change z ≤ (outerFastScale z j)^2
      exact hj.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ (hz₁.trans hj) (by decide : 1 ≤ 2))
  have invLog : Real.log (μ⁻¹) = (4*D)*Real.log z := by
    dsimp only [z,X]
    rw [Real.log_inv,Real.log_rpow (Real.rpow_pos_of_pos hμ₀ _),Real.log_rpow hμ₀]
    field_simp [hD.ne']
  have cap : Real.log (μ⁻¹) ≤ (4*D)*outerFastScale z n := by
    rw [invLog]
    have hzlog : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hzpos).trans (by linarith)
    exact mul_le_mul_of_nonneg_left (hzlog.trans (steps n)) (by positivity)
  obtain ⟨hY,hf,pay,hmass,hrem⟩ := quarter z hz n
  have hu : 0 ≤ outerFastScale z n := hzpos.le.trans (steps n)
  refine ⟨?_,hY,hf,hmass,hrem,?_⟩
  · calc
      μ⁻¹ = Real.exp (Real.log (μ⁻¹)) := (Real.exp_log (inv_pos.mpr hμ₀)).symm
      _ ≤ Real.exp ((4*D)*outerFastScale z n) := Real.exp_le_exp.mpr cap
      _ ≤ Real.exp (A*outerFastScale z n) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hu)
      _ ≤ Y := pay
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hu)).trans pay

theorem eventually_outer_quarter_frequency_pays_mach_inverse
    {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      ∀ n : ℕ,
        let Y := Real.exp ((outerFastScale z n)^(3/2:ℝ)/4)
        let f := outerLayerFrequency z n
        μ⁻¹ ≤ Y ∧ 1 ≤ Y ∧ Y^4 = f ∧ 12/f ≤ η ∧ 8/Y ≤ η :=
  (eventually_outer_quarter_frequency_pays_mach_and_fixed_cost hD hη 0).mono fun _ h n =>
    let ⟨hμY,hY,hf,hmass,hrem,_⟩ := h n
    ⟨hμY,hY,hf,hmass,hrem⟩

end ChaplyginBlowup.Seed
