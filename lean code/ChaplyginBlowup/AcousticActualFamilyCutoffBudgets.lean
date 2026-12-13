import ChaplyginBlowup.AcousticActualCutoffSourceDifferences
import ChaplyginBlowup.AcousticFamilySourceDifferences
import ChaplyginBlowup.AcousticCutoffStateL2

/-! The actual cutoff sources of the whole original array inherit
the two source budgets with unit leading coefficients. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 4000000 in
/-- For large dyadic cutoffs, the actual source budgets of the whole
array have the original norms plus an arbitrarily small tolerance.
All cutoff corrections use the same physical states and coefficients. -/
theorem eventually_family_actual_cutoff_source_costs {A : Type*} [Fintype A] {T L : ℝ}
    (hT : 0 ≤ T) (hL : 0 ≤ L) {U F W : A → Variables ℝ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hU : ∀ a, (U a).Sobolev (timeMeasure T))
    (hF : ∀ a, (F a).Sobolev (timeMeasure T)) (hW : ∀ a, (W a).Sobolev (timeMeasure T))
    (hp : ∀ a, MemLp (U a).p 2 ((timeMeasure T).prod volume))
    (hq : ∀ a, MemLp (U a).q 2 ((timeMeasure T).prod volume))
    (hFO : ordinaryNorm (timeMeasure T) (familyKinetic F) ≠ ⊤)
    (hWA : sourceNorm (timeMeasure T) (familyKinetic W) ≠ ⊤)
    (hCoeff : ∀ᵐ t ∂timeMeasure T, ∀ x : Space,
      DifferentiableAt ℝ c (t,x) ∧ c (t,x) ≠ 0 ∧ DifferentiableAt ℝ (fun y => v (t,y)) x ∧
      |(c (t,x))⁻¹| ≤ L ∧ ‖v (t,x)‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => (c (t,y))⁻¹) x‖ ≤ L ∧
      ‖x‖*‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ L) :
    let τ := timeMeasure T
    let R (n : ℕ) := (2:ℝ)^n
    let χ (n : ℕ) := outerCutoff (R n)
    let O (n : ℕ) (a : A) : Variables ℝ := ⟨cutPressureSourceOfWeakGradient (χ n) c (U a) (F a).p v,
      fun z => ((F a).spatialCut (R n)).q z+weakPotentialCutGradient (χ n) (U a) v z,
      cutPotentialSource (χ n) (U a).potential (F a).potential v⟩
    let Z (n : ℕ) (a : A) := (W a).spatialCut (R n)
    (∀ n a, (O n a).Sobolev τ) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop,
      ordinaryNorm τ (familyKinetic (O n)) ≤ ordinaryNorm τ (familyKinetic F)+ε ∧
      sourceNorm τ (familyKinetic (Z n)) ≤ sourceNorm τ (familyKinetic W)+ε := by
  intro τ R χ O Z hO ε hε
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  have hZ (n : ℕ) (a : A) : (Z n a).Sobolev τ := (hW a).spatialCut_preserves (hR n)
  apply eventually_family_source_costs_of_difference F W O Z hF hW hO hZ _ _ hε
  · intro a
    have hFo : ordinaryNorm τ (F a).kinetic ≠ ⊤ :=
      ne_top_of_le_ne_top hFO (ordinaryNorm_le_componentNorm τ (fun a => (F a).kinetic) a)
    let D (n : ℕ) (z : SpaceTime) := |(O n a).p z-((F a).spatialCut (R n)).p z|+
      ‖weakPotentialCutGradient (χ n) (U a) v z‖
    have h₁ : Tendsto (fun n => ordinaryNorm τ ((F a).cutError (R n))) atTop (𝓝 0) :=
      (hF a).spatialCut_source_convergence_dyadic.1 hFo
    have h₂ : Tendsto (fun n => ordinaryNorm τ (D n)) atTop (𝓝 0) :=
      weakCutForcing_ordinary_tendsto_zero hT hL (G := (F a).p) (U a) ((hU a).size_memLp (hp a) (hq a)) hCoeff
    have hD : Tendsto (fun n => ordinaryNorm τ ((F a).cutError (R n))+ordinaryNorm τ (D n)) atTop (𝓝 0) :=
      by simpa only [add_zero] using h₁.add h₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞))) hD
      (Eventually.of_forall fun _ => bot_le)
    exact Eventually.of_forall fun n => ordinaryNorm_actual_cut_source_difference_le (R := R n) (U := U a)
      (c := c) (v := v) (hF a) (hO n a) ((hF a).spatialCut_preserves (hR n))
  · intro a
    have hWa : sourceNorm τ (W a).kinetic ≠ ⊤ :=
      ne_top_of_le_ne_top hWA (sourceNorm_le_componentNorm τ (fun a => (W a).kinetic) a)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ≥0∞)))
      ((hW a).spatialCut_source_convergence_dyadic.2 hWa) (Eventually.of_forall fun _ => bot_le)
    exact Eventually.of_forall fun n => sourceNorm_cut_source_difference_le (W a) (R n)

end ChaplyginBlowup.Acoustic
