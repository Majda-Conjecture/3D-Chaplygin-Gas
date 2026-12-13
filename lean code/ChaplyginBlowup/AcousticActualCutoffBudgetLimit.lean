import ChaplyginBlowup.AcousticCutSourceNormBounds
import ChaplyginBlowup.AcousticWeakCutoffForcingLimit

/-! Send the two actual cutoff source budgets back to the original
ordinary and annular source budgets along the dyadic outer radii. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev ChaplyginBlowup.Dyadic

set_option maxHeartbeats 2200000 in
/-- For the original spatial cutoff, the two actual source budgets are
eventually bounded by their respective original budgets plus any
positive tolerance. The pressure and gradient cutoff errors come from
the original state on the same physical time window. -/
theorem eventually_actual_cutoff_source_costs {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {U F W : Variables ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hF : F.Sobolev (timeMeasure T)) (hW : W.Sobolev (timeMeasure T))
    (hU : MemLp U.size 2 ((timeMeasure T).prod volume))
    (hCoeff : ∀ᵐ t ∂timeMeasure T, ∀ x : Space,
      DifferentiableAt ℝ c (t,x) ∧ c (t,x) ≠ 0 ∧ DifferentiableAt ℝ (fun y => v (t,y)) x ∧
      |(c (t,x))⁻¹| ≤ L ∧ ‖v (t,x)‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => (c (t,y))⁻¹) x‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L)
    (hFO : ordinaryNorm (timeMeasure T) F.kinetic ≠ ⊤)
    (hWA : sourceNorm (timeMeasure T) W.kinetic ≠ ⊤) :
    let τ := timeMeasure T
    let R (n : ℕ) := (2:ℝ)^n
    let χ (n : ℕ) := outerCutoff (R n)
    let O (n : ℕ) : Variables ℝ := ⟨cutPressureSourceOfWeakGradient (χ n) c U F.p v,
      fun z => (F.spatialCut (R n)).q z+weakPotentialCutGradient (χ n) U v z,
      cutPotentialSource (χ n) U.potential F.potential v⟩
    (∀ n, (O n).Sobolev τ) →
    ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in atTop,
      ordinaryNorm τ (O n).kinetic ≤ ordinaryNorm τ F.kinetic + δ ∧
      sourceNorm τ (W.spatialCut (R n)).kinetic ≤ sourceNorm τ W.kinetic + δ := by
  intro τ R χ O hO δ hδ
  let E (n : ℕ) (z : SpaceTime) := |(O n).p z-(F.spatialCut (R n)).p z|+
    ‖weakPotentialCutGradient (χ n) U v z‖
  have hC := hF.spatialCut_source_convergence_dyadic.1 hFO
  have hW' := hW.spatialCut_source_convergence_dyadic.2 hWA
  have hE : Tendsto (fun n => ordinaryNorm τ (E n)) atTop (𝓝 0) :=
    weakCutForcing_ordinary_tendsto_zero hT hL (G := F.p) U hU hCoeff
  have hFE : Tendsto (fun n => ordinaryNorm τ (F.cutError (R n))+ordinaryNorm τ (E n)) atTop (𝓝 0) := by
    simpa only [add_zero] using hC.add hE
  filter_upwards [hFE.eventually_lt_const hδ,hW'.eventually_lt_const hδ] with n hn nw
  have hR : 0 < R n := by dsimp only [R]; positivity
  have hO' := ordinaryNorm_actual_cut_source_le (R := R n) (U := U) (c := c) (v := v)
    hF (hO n) (hF.spatialCut_preserves hR)
  have hWO := hW.weighted_spatialCut_le hR
  have he : ordinaryNorm τ F.kinetic+ordinaryNorm τ (F.cutError (R n))+ordinaryNorm τ (E n) ≤
      ordinaryNorm τ F.kinetic+δ := by
    rw [add_assoc]
    exact add_le_add_right hn.le _
  exact ⟨hO'.trans he,hWO.trans (add_le_add_right nw.le _)⟩

end ChaplyginBlowup.Acoustic
