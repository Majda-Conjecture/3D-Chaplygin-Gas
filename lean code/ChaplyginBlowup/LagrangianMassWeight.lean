import ChaplyginBlowup.TimePoincareSmooth

/-! Integrate the evolution of the mass weight in time and compare it with a fixed spatial weight.
The resulting two-endpoint estimate contains a single factor exp(½ ∫ ‖γ‖∞ dt). -/

noncomputable section

open Set Filter MeasureTheory
open scoped Interval

namespace ChaplyginBlowup

def accumulatedMassResidual (γ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in 0..t, γ s

theorem accumulatedMassResidual_oscillation {T : ℝ} (hT : 0 ≤ T)
    {γ B : ℝ → ℝ} (hγ : IntervalIntegrable γ volume 0 T)
    (hB : IntervalIntegrable B volume 0 T)
    (hmajor : ∀ t ∈ Icc 0 T, |γ t| ≤ B t)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    |accumulatedMassResidual γ t - accumulatedMassResidual γ s| ≤ ∫ r in 0..T, B r := by
  have horder (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
      |accumulatedMassResidual γ b - accumulatedMassResidual γ a| ≤ ∫ r in 0..T, B r := by
    have hsab : uIcc a b ⊆ uIcc 0 T := by
      rw [uIcc_of_le hab, uIcc_of_le hT]
      exact Icc_subset_Icc ha hb
    have hs0a : uIcc 0 a ⊆ uIcc 0 T := by
      rw [uIcc_of_le ha, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl (hab.trans hb)
    have hi := hγ.mono_set hsab
    have hbInt := hB.mono_set hsab
    have he : accumulatedMassResidual γ b - accumulatedMassResidual γ a =
        ∫ r in a..b, γ r := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hγ.mono_set hs0a) hi
      unfold accumulatedMassResidual
      rw [← hadd, add_sub_cancel_left]
    rw [he, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hbound : (∫ r in a..b, ‖γ r‖) ≤ ∫ r in a..b, B r :=
      intervalIntegral.integral_mono_on hab hi.norm hbInt (fun r hr => by
        rw [Real.norm_eq_abs]
        exact hmajor r (Icc_subset_Icc ha hb hr))
    refine hbound.trans (intervalIntegral.integral_mono_interval ha hab hb ?_ hB)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    exact (abs_nonneg (γ r)).trans (hmajor r (Ioc_subset_Icc_self hr))
  rcases le_total s t with hst | hts
  · exact horder s t hs.1 hst ht.2
  · rw [abs_sub_comm]
    exact horder t s ht.1 hts hs.2

/-- The factors used on both coordinates can be compared with one positive
constant in time. A static initial-density factor can multiply both sides. -/
theorem exists_reference_mass_factor {T : ℝ} (hT : 0 ≤ T)
    {γ B : ℝ → ℝ} (hγ : IntervalIntegrable γ volume 0 T)
    (hB : IntervalIntegrable B volume 0 T)
    (hmajor : ∀ t ∈ Icc 0 T, |γ t| ≤ B t) :
    ∃ a > 0, ∀ t ∈ Icc 0 T,
      a ≤ Real.exp (-accumulatedMassResidual γ t / 2) ∧
      Real.exp (-accumulatedMassResidual γ t / 2) ≤
        Real.exp ((∫ r in 0..T, B r)/2)*a := by
  let k := fun t => Real.exp (-accumulatedMassResidual γ t / 2)
  have hac : ContinuousOn (accumulatedMassResidual γ) (Icc 0 T) := by
    change ContinuousOn (fun t => ∫ s in 0..t, γ s) (Icc 0 T)
    exact (uIcc_of_le hT) ▸ intervalIntegral.continuousOn_primitive_interval' hγ left_mem_uIcc
  have hx : ContinuousOn (fun t => -accumulatedMassResidual γ t / 2) (Icc 0 T) :=
    hac.neg.div_const 2
  have hk : ContinuousOn k (Icc 0 T) := Real.continuous_exp.comp_continuousOn hx
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_rfl,hT⟩ hk
  refine ⟨k s,Real.exp_pos _,fun t ht => ⟨hmin ht,?_⟩⟩
  have h := accumulatedMassResidual_oscillation hT hγ hB hmajor ht hs
  have hh := (le_abs_self (accumulatedMassResidual γ s - accumulatedMassResidual γ t)).trans h
  change Real.exp (-accumulatedMassResidual γ t / 2) ≤
    Real.exp ((∫ r in 0..T, B r)/2)*Real.exp (-accumulatedMassResidual γ s / 2)
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith only [hh]

end ChaplyginBlowup
