import ChaplyginBlowup.FirstPacketActualParentRadialInputs
import ChaplyginBlowup.ClosedSoundEquationsAgreement
import ChaplyginBlowup.ExactClosedBackgroundInverseResiduals

/-! The actual exact parent supplies all six radial coefficients on its
physical representative. Its residual vanishes on both time faces too. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open Seed

theorem ClosedSoundVelocityRepresentatives.exact_parent_radial_envelope
    {T Tseed δ : ℝ} {hT : 0 < T} {f : Flow}
    (A : ClosedSoundVelocityRepresentatives hT (3/4)
      (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (Function.uncurry f.v))
    (sol : SolvesOn f Tseed) (hWindow : T ≤ Tseed)
    (radial : SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) f)
    (range : ∀ (t : Icc (0:ℝ) T) x,
      3/4 ≤ A.C (t,x) ∧ A.C (t,x) ≤ 5/4 ∧ ‖A.V (t,x)‖ ≤ (1/2)*A.C (t,x)) :
    EqOn (soundResidual A.V A.C) 0 (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ∧
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    ∃ E : ℝ → ℝ, Measurable E ∧ AntitoneOn E (Ioi 0) ∧ (∀ r, 0 ≤ E r) ∧
      IntegrableOn E (Ioi 0) ∧
      eLpNorm E 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm E 4 ν ≤ ENNReal.ofReal (7*δ) ∧
      ∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients A.C A.V (t,x) i ≤ E ‖x‖ := by
  have exactSound := ((solves_iff_sound_equations sol.positiveTime sol.smoothV
    sol.smoothRho sol.positiveRho).mp sol).of_closed_eqOn hWindow A.sound_eq A.velocity_agree
  refine ⟨soundResidual_eqOn_zero_of_soundEquations hT (isOpen_Ioo.prod isOpen_univ)
    A.sound_joint A.velocity_joint A.closed_subset_collar exactSound,?_⟩
  have original (t : Icc (0:ℝ) T) (x : Space) :
      3/4 ≤ (f.ρ t x)⁻¹ ∧ (f.ρ t x)⁻¹ ≤ 5/4 ∧ ‖f.v t x‖ ≤ (1/2)*(f.ρ t x)⁻¹ := by
    simpa only [A.sound_eq (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩),
      A.velocity_agree (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩),
      Function.uncurry_apply_pair] using range t x
  have parentRange (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : ‖f.v t x‖ ≤ 1 ∧ (f.ρ t x)⁻¹ ≤ 2 :=
    ⟨by linarith only [(original ⟨t,Ioo_subset_Icc_self ht⟩ x).2.1,
        (original ⟨t,Ioo_subset_Icc_self ht⟩ x).2.2],
      (original ⟨t,Ioo_subset_Icc_self ht⟩ x).2.1.trans (by norm_num)⟩
  obtain ⟨E,meas,anti,non,integ,cost,coefficients⟩ :=
    SeedSpatialRadialEnvelope.exact_firstOrder_coefficients (sol.restrict_time hT hWindow)
      (by norm_num : (0:ℝ) ≤ 2) parentRange (radial.restrict_time hWindow)
  refine ⟨E,meas,anti,non,integ,by
    simpa only [show max (2:ℝ) (3*2+1) = 7 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7)] using cost,?_⟩
  exact fun t ht x i => by
    have near : Icc (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 ((t,x) : SpaceTime) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    rw [newtonFirstOrderCoefficients_eq_of_eventuallyEq
      (Filter.mem_of_superset near (fun _ hw => A.sound_eq hw))
      (Filter.mem_of_superset near (fun _ hw => A.velocity_agree hw))]
    exact (coefficients t ht x).2 i

end ChaplyginBlowup.Acoustic
