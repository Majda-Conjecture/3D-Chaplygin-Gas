import ChaplyginBlowup.OuterMachQuarterFrequency
import ChaplyginBlowup.SeedHessianReserveAtMach

/-! The quarter-frequency and signed parent payments at any specified
positive tolerance. They hold through the full seed time. -/

noncomputable section
open Set Filter
open scoped Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem eventually_first_packet_hessian_clock_at_tolerance
    {D C η : ℝ} (hD : 0 < D) (hC : 0 ≤ C) (hη : 0 < η) (hη₁ : η ≤ 1/16) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let X := μ^(-1/D)
      let z := X^(1/4:ℝ)
      let Tseed := 6*X^(-(498:ℝ))/μ
      let Y := Real.exp (z^(3/2:ℝ)/4)
      let freq := outerLayerFrequency z 0
      1 ≤ X ∧ 2 ≤ Y ∧ Y^4 = freq ∧ μ⁻¹ ≤ Y ∧ 12/freq ≤ η ∧ 8/Y ≤ η ∧
      ∀ {T : ℝ}, 0 ≤ T → T ≤ Tseed → T ≤ Y ∧ (C*μ^2)*T^2/Real.pi^2 ≤ η := by
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  filter_upwards [eventually_outer_quarter_frequency_pays_mach_and_fixed_cost hD hη 0,
    eventually_seed_hessian_reserve_at_mach (C := C/(4*η)) hD (by positivity),
    grow.eventually (eventually_ge_atTop (6:ℝ)),self_mem_nhdsWithin] with μ quarter reserve large hμ
  intro X z Tseed Y freq
  have hm : 0 < μ := hμ
  have hx : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 6).trans large
  obtain ⟨mach,_oneY,scale,massGate,tailGate,_fixed⟩ := quarter 0
  have yPos : 0 < Y := Real.exp_pos _
  have hY : 2 ≤ Y := by
    have gate : 8 ≤ (1/16:ℝ)*Y := (div_le_iff₀ yPos).mp (tailGate.trans hη₁)
    linarith only [gate]
  refine ⟨hx,hY,scale,mach,massGate,tailGate,?_⟩
  intro T hT window
  have slow : 6*X^(-(498:ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (zero_le_one.trans hx),Real.rpow_ofNat,← div_eq_mul_inv]
    exact (div_le_one (pow_pos (zero_lt_one.trans_le hx) _)).mpr
      (large.trans (le_self_pow₀ hx (by decide : (498:ℕ) ≠ 0)))
  refine ⟨window.trans ((div_le_div_of_nonneg_right slow hm.le).trans ((one_div μ).le.trans mach)),?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  calc
    (C*μ^2)*T^2 = ((C/(4*η))*(μ*T)^2)*(4*η) := by field_simp [hη.ne']
    _ ≤ (Real.pi^2/4)*(4*η) := mul_le_mul_of_nonneg_right (reserve hT window) (by positivity)
    _ = η*Real.pi^2 := by ring

end ChaplyginBlowup.Seed
