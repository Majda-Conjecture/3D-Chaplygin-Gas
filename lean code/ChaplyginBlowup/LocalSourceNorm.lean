import ChaplyginBlowup.AcousticTail

/-! On a finite time interval the spacetime L² error controls the error in the L¹ₜL²ₓ norm of the potential source. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic

theorem mixed_l1l2_le_spacetime_l2 {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] {τ : Measure X} {μ : Measure Y} [SFinite μ] {F : X × Y → E}
    (hm : AEStronglyMeasurable F (τ.prod μ)) :
    (∫⁻ t, eLpNorm (fun x => F (t,x)) 2 μ ∂τ) ≤ (τ univ)^((2:ℝ)⁻¹)*eLpNorm F 2 (τ.prod μ) := by
  have root (y : ℝ≥0∞) : (y^(2:ℕ))^((2:ℝ)⁻¹) = y := ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) y
  let m := fun t => eLpNorm (fun x => F (t,x)) 2 μ
  have hmeas : AEMeasurable m τ := by
    have eq (t) : m t = (∫⁻ x, ‖F (t,x)‖ₑ^2 ∂μ)^((2:ℝ)⁻¹) := by
      rw [← l2_square_integral]
      exact (root _).symm
    simp_rw [show m = _ from funext eq]
    exact ((hm.enorm.pow_const (2:ℕ)).lintegral_prod_right' (ν := μ)).pow_const _
  have hsq : (∫⁻ t, (m t)^2 ∂τ) = (eLpNorm F 2 (τ.prod μ))^2 := by
    simp only [m,l2_square_integral]
    exact (lintegral_prod _ (hm.enorm.pow_const (2:ℕ))).symm
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq τ Real.HolderConjugate.two_two
    (show AEMeasurable (fun _ : X => (1:ℝ≥0∞)) τ from aemeasurable_const) hmeas
  simpa only [Pi.mul_apply,one_mul,ENNReal.rpow_two,one_pow,lintegral_const,hsq,one_div,
    root] using h

theorem mixed_l1l2_vanish {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {τ : Measure X} {μ : Measure Y} [IsFiniteMeasure τ] [SFinite μ] {F : ℕ → X × Y → E}
    (hm : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) (τ.prod μ))
    (hlim : Tendsto (fun n => eLpNorm (F n) 2 (τ.prod μ)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ t, eLpNorm (fun x => F n (t,x)) 2 μ ∂τ) atTop (𝓝 0) := by
  have hB : (τ univ)^((2:ℝ)⁻¹) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hs := ((ENNReal.continuous_const_mul hB).tendsto _).comp hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n => (τ univ)^((2:ℝ)⁻¹)*eLpNorm (F n) 2 (τ.prod μ)) atTop (𝓝 0) by
      simpa only [Function.comp_def,mul_zero] using hs) (Eventually.of_forall fun _ => bot_le)
  exact hm.mono (fun _ hn => mixed_l1l2_le_spacetime_l2 hn)

end ChaplyginBlowup.Acoustic
