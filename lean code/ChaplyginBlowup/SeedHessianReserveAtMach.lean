import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! The one-sided enthalpy bound of the exact seed keeps its
coercivity reserve throughout the shorter first packet window. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

theorem eventually_seed_hessian_reserve_at_mach
    {D C : ℝ} (hD : 0 < D) (hC : 0 ≤ C) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let x := μ^(-1/D)
      let τ := 6*x^(-(498:ℝ))
      ∀ {T : ℝ}, 0 ≤ T → T ≤ τ/μ → C*(μ*T)^2 ≤ Real.pi^2/4 := by
  let X (μ : ℝ) := μ^(-1/D)
  let S (μ : ℝ) := 6*(X μ)^(-(498:ℝ))
  have hx : Tendsto X (𝓝[>] (0:ℝ)) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num) hD)
  have hw : Tendsto (fun x : ℝ => x^(-(498:ℝ))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hS : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [S,Function.comp_def,mul_zero] using
      (tendsto_const_nhds.mul (hw.comp hx) :
        Tendsto (fun μ => (6:ℝ)*(X μ)^(-(498:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 ((6:ℝ)*0)))
  have hCtime : Tendsto (fun μ => C*S μ^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_pow two_ne_zero,mul_zero] using
      (tendsto_const_nhds.mul (hS.pow 2) : Tendsto (fun μ => C*S μ^2) (𝓝[>] (0:ℝ)) (𝓝 (C*0^2)))
  have hGate := hCtime.eventually (Iio_mem_nhds (show 0 < Real.pi^2/4 by positivity))
  filter_upwards [hGate,(self_mem_nhdsWithin : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ∈ Ioi 0)] with μ hGate hμ
  intro x τ T hT hWin
  have hp : 0 < μ := hμ
  have ht : μ*T ≤ τ := by
    have mono := mul_le_mul_of_nonneg_left hWin hp.le
    have eq : μ*(τ/μ) = τ := by field_simp [hp.ne']
    rwa [eq] at mono
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp.le hT) ht 2) hC).trans
    (le_of_lt hGate)

end ChaplyginBlowup.Seed
