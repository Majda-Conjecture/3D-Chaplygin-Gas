import ChaplyginBlowup.AcousticWeakCutoffSourceCost

/-! Exhaust the original space by dyadic cutoffs, with the physical
ordinary forcing correction estimated on its true annular support. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 1600000 in
/-- The actual pressure and gradient cutoff corrections tend to zero in
the original ordinary norm along the manuscript's dyadic cutoffs. -/
theorem weakCutForcing_ordinary_tendsto_zero {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {c G : SpaceTime → ℝ} {v : SpaceTime → Space} (U : Variables ℝ)
    (hU : MemLp U.size 2 ((timeMeasure T).prod volume))
    (hCoeff : ∀ᵐ t ∂timeMeasure T, ∀ x : Space,
      DifferentiableAt ℝ c (t,x) ∧ c (t,x) ≠ 0 ∧ DifferentiableAt ℝ (fun y => v (t,y)) x ∧
      |(c (t,x))⁻¹| ≤ L ∧ ‖v (t,x)‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => (c (t,y))⁻¹) x‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L) :
    let τ := timeMeasure T
    let χ (n : ℕ) := outerCutoff ((2:ℝ)^n)
    let E (n : ℕ) (z : SpaceTime) := |cutPressureSourceOfWeakGradient (χ n) c U G v z-cutField (χ n) G z|+
      ‖weakPotentialCutGradient (χ n) U v z‖
    Tendsto (fun n => ordinaryNorm τ (E n)) atTop (𝓝 0) := by
  intro τ χ E
  obtain ⟨K,hK,hB⟩ := weakCutForcing_ordinary_tail_bound
  let M := K*L*Real.sqrt T*lpNorm U.size 2 (τ.prod volume)
  have hPow : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hR : Tendsto (fun n : ℕ => M/(2:ℝ)^n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hPow
  have hR' : Tendsto (fun n : ℕ => ENNReal.ofReal (M/(2:ℝ)^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞))) hR'
    (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro n
  let R : ℝ := (2:ℝ)^n
  have hR₀ : 0 < R := by dsimp [R]; positivity
  let S := {z : SpaceTime | R ≤ ‖z.2‖ ∧ ‖z.2‖ ≤ 2*R}
  have hLP : lpNorm (S.indicator U.size) 2 (τ.prod volume) ≤ lpNorm U.size 2 (τ.prod volume) := by
    apply lpNorm_mono_real hU
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,Real.norm_of_nonneg (show 0 ≤ U.size z from Real.sqrt_nonneg _)]
    · rw [indicator_of_notMem hz,norm_zero]
      exact Real.sqrt_nonneg _
  have hB₀ := hB hT hL (G := G) U hU hCoeff hR₀
  refine hB₀.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ K*L/R*Real.sqrt T*lpNorm U.size 2 (τ.prod volume) :=
      mul_le_mul_of_nonneg_left hLP (by positivity)
    _ = M/(2:ℝ)^n := by dsimp [M,R]; ring

end ChaplyginBlowup.Acoustic
