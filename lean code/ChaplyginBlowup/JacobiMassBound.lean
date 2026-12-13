import ChaplyginBlowup.LagrangianMassPoincare

/-! Uniform lower comparison in the mass-weighted variational graph. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Interval ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The density upper bound at the initial slice propagates to the actual
mass weight with one integral of the relative mass residual. -/
theorem lagrangianMass_pos_le_of_flow_of_contDiffTwo {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 2 X O) (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρpos : ∀ z ∈ U, 0 < ρ z) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {C : ℝ} (hC : ∀ a, ρ (0, a) ≤ C)
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 T)
    (hBγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ B t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
    0 < lagrangianMass X ρ (t, a) ∧
      lagrangianMass X ρ (t, a) ≤ C * Real.exp (∫ s in 0..T, B s) := by
  let γ := relativeMassResidual ρ v
  let g (s : ℝ) := γ (flowLift X (s, a))
  have hIn (s : ℝ) (hs : s ∈ Icc 0 T) : (s, a) ∈ O := hSlab ⟨hs, mem_univ _⟩
  have hρne (z : SpaceTime) (hz : z ∈ U) := (hρpos z hz).ne'
  have hG : ContinuousOn g (Icc 0 T) :=
    ((relativeMassResidual_contDiffOn_one_of_two hU hρ hv hρne).continuousOn.comp
      (continuous_fst.continuousOn.prodMk hX.continuousOn) hmap).comp
        (continuous_id.prodMk continuous_const).continuousOn hIn
  have hOsc := accumulatedMassResidual_oscillation hT (hG.intervalIntegrable_of_Icc hT) hB
    (fun s hs => hBγ s hs a) ht (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
  have hPrim : |accumulatedMassResidual g t| ≤ ∫ s in 0..T, B s := by
    simpa only [accumulatedMassResidual, intervalIntegral.integral_same, zero_sub, abs_neg] using hOsc
  have h₀ : 0 < ρ (0, a) := by
    have h := hρpos _ (hmap (hIn 0 ⟨le_rfl, hT⟩))
    simpa only [flowLift, hinit a] using h
  rw [lagrangianMass_eq_initial_mul_exp_of_contDiffTwo hO hU hX hv hρ hρne hmap hflow hinit hIn ht]
  exact ⟨mul_pos h₀ (Real.exp_pos _), mul_le_mul (hC a)
    (Real.exp_le_exp.mpr (le_trans (le_abs_self _) hPrim)) (Real.exp_pos _).le (h₀.le.trans (hC a))⟩

theorem lagrangianMass_pos_le_of_flow {T : ℝ} (hT : 0 ≤ T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ z ∈ U, 0 < ρ z) (hmap : MapsTo (flowLift X) O U)
    (hflow : EqOn (directional (1, 0) X) (v ∘ flowLift X) O)
    (hinit : ∀ a, X (0, a) = a)
    (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {C : ℝ} (hC : ∀ a, ρ (0, a) ≤ C)
    {B : ℝ → ℝ} (hB : IntervalIntegrable B volume 0 T)
    (hBγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t, a))| ≤ B t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (a : Space) :
    0 < lagrangianMass X ρ (t, a) ∧
      lagrangianMass X ρ (t, a) ≤ C * Real.exp (∫ s in 0..T, B s) :=
  lagrangianMass_pos_le_of_flow_of_contDiffTwo hT hO hU
    (hX.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    (hρ.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hρpos hmap hflow hinit hSlab hC hB hBγ t ht a

set_option maxHeartbeats 600000 in
/-- For the actual multiplication by (w₀⁻¹/²), an upper bound on the
mass gives a uniform lower bound in the Bochner norm. -/
theorem lagrangianMassMultiplier_norm_lower {T C : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hw : ∀ t ∈ Icc 0 T, ∀ a, 0 < lagrangianMass X ρ (t, a) ∧ lagrangianMass X ρ (t, a) ≤ C)
    (M : TimeL2 T (Lp Space 2 (volume : Measure Space)) →L[ℝ] TimeL2 T (Lp Space 2 (volume : Measure Space)))
    (hM : ∀ u : TimeL2 T (Lp Space 2 (volume : Measure Space)), ∀ᵐ t ∂timeMeasure T, ∀ᵐ a ∂volume,
      (M u t) a = (Real.sqrt (lagrangianMass X ρ (t, a)))⁻¹ • u t a)
    (u : TimeL2 T (Lp Space 2 (volume : Measure Space))) : ‖u‖ ≤ Real.sqrt C * ‖M u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hM u, ae_restrict_mem measurableSet_Ioc] with t ht hts
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ht] with a ha
  obtain ⟨hp, hb⟩ := hw t (Ioc_subset_Icc_self hts) a
  let w := Real.sqrt (lagrangianMass X ρ (t, a))
  have hwp : 0 < w := Real.sqrt_pos.mpr hp
  have hS : w ≤ Real.sqrt C := Real.sqrt_le_sqrt hb
  have hOne : 1 ≤ Real.sqrt C * w⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div hwp).2 hS
  rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwp), ← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) hOne

end ChaplyginBlowup.Acoustic
