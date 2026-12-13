import ChaplyginBlowup.ExactSeedWindowRestriction
import ChaplyginBlowup.ExactFlowRadialCoefficients
import ChaplyginBlowup.OuterClosedBackgroundIdentification
import ChaplyginBlowup.PreparedPacketExteriorCoefficients
import ChaplyginBlowup.OuterFinitePhysicalFeedbackEnvelope
import ChaplyginBlowup.AcousticWeightedSourceCost

/-! The same actual parent's spatial radial envelope supplies time
coefficients and a bounded feedback envelope for its closed inverse. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Acoustic
open Seed

/-- No time-coefficient or bounded radial envelope is assumed. The exact
PDE supplies time derivatives; clipping preserves radial integrability. -/
theorem ClosedSoundVelocityRepresentatives.exact_parent_radial_inputs_of_upper_bounds
    {T Tseed δ m : ℝ} {hT : 0 < T} {f : Flow}
    (A : ClosedSoundVelocityRepresentatives hT m
      (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (Function.uncurry f.v))
    (hm : 0 < m)
    (sol : SolvesOn f Tseed) (hWindow : T ≤ Tseed) (hδ : 0 ≤ δ)
    (radial : SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) f)
    (range : ∀ (t : Icc (0:ℝ) T) x,
      A.C (t,x) ≤ 2 ∧ ‖A.V (t,x)‖ ≤ 1) :
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    ∃ (B : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ Measurable B ∧ AntitoneOn B (Ioi 0) ∧
      (∀ r, 0 ≤ B r) ∧ (∀ r, B r ≤ M) ∧ IntegrableOn B (Ioi 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial A.C (t,x)| ≤ B ‖x‖ ∧
        ‖fderiv ℝ A.V (t,x) (1,0)‖ ≤ B ‖x‖) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => A.C (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖velocityJacobian A.V (t,x)‖ ≤ B ‖x‖) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, 2*‖velocityJacobian A.V (t,x)‖+
        |relativeMassResidual (fun w => (A.C w)⁻¹) A.V (t,x)| ≤ B ‖x‖) ∧
      eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ ENNReal.ofReal (21*δ) ∧
      T*(eLpNorm B 4 ν).toReal^(4/3:ℝ) ≤ (21*δ)^(4/3:ℝ) := by
  intro ν
  have parentRange (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : ‖f.v t x‖ ≤ 1 ∧ (f.ρ t x)⁻¹ ≤ 2 := by
    have ht' := Ioo_subset_Icc_self ht
    simpa only [A.sound_eq (show (t,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨ht',mem_univ x⟩),
      A.velocity_agree (show (t,x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨ht',mem_univ x⟩),
      Function.uncurry_apply_pair] using (range ⟨t,ht'⟩ x).symm
  obtain ⟨E,meas,anti,non,_integ,cost,coefficients⟩ :=
    SeedSpatialRadialEnvelope.exact_firstOrder_coefficients (sol.restrict_time hT hWindow)
      (by norm_num : (0:ℝ) ≤ 2) parentRange (radial.restrict_time hWindow)
  have paid : eLpNorm E 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm E 4 ν ≤
      ENNReal.ofReal ((21*δ)/3) := by
    simpa only [show max (2:ℝ) (3*2+1) = 7 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 7),
      show (21*δ)/3 = 7*δ by ring] using cost
  have near (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      Icc (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 ((t,x) : SpaceTime) :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have actual (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (i : Fin 6) :
      newtonFirstOrderCoefficients A.C A.V (t,x) i ≤ E ‖x‖ := by
    rw [newtonFirstOrderCoefficients_eq_of_eventuallyEq
      (Filter.mem_of_superset (near t ht x) (fun _ hw => A.sound_eq hw))
      (Filter.mem_of_superset (near t ht x) (fun _ hw => A.velocity_agree hw))]
    exact (coefficients t ht x).2 i
  obtain ⟨B,M,hM,bMeas,bAnti,bNon,bCap,bTime,bSpace,bFeedback,bBudget,_moment⟩ :=
    exists_finite_background_feedback_envelope hT (isOpen_Ioo.prod isOpen_univ)
      A.closed_subset_collar A.sound_joint A.velocity_joint
      (fun z _ => (half_pos hm).trans_le (A.lower z))
      meas anti (fun r _ => non r)
      (fun t ht x _ => by
        simpa [newtonFirstOrderCoefficients] using
          And.intro (actual t ht x 0) (And.intro (actual t ht x 1)
            (And.intro (actual t ht x 2) (And.intro (actual t ht x 3) (actual t ht x 4))))) paid
  exact ⟨B,M,hM,bMeas,bAnti,bNon,bCap,
    memLp_one_iff_integrable.mp ⟨bMeas.aestronglyMeasurable,
      (le_self_add.trans bBudget).trans_lt ENNReal.ofReal_lt_top⟩,
    bTime,bSpace,bFeedback,bBudget,
    (radial_acousticMoment_le_of_small_envelope hT (mul_nonneg (by norm_num) hδ) B bBudget).2⟩

/-- The first packet uses its original narrower sound-speed range. -/
theorem ClosedSoundVelocityRepresentatives.exact_parent_radial_inputs
    {T Tseed δ : ℝ} {hT : 0 < T} {f : Flow}
    (A : ClosedSoundVelocityRepresentatives hT (3/4)
      (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (Function.uncurry f.v))
    (sol : SolvesOn f Tseed) (hWindow : T ≤ Tseed) (hδ : 0 ≤ δ)
    (radial : SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) f)
    (range : ∀ (t : Icc (0:ℝ) T) x,
      3/4 ≤ A.C (t,x) ∧ A.C (t,x) ≤ 5/4 ∧ ‖A.V (t,x)‖ ≤ (1/2)*A.C (t,x)) :
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    ∃ (B : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ Measurable B ∧ AntitoneOn B (Ioi 0) ∧
      (∀ r, 0 ≤ B r) ∧ (∀ r, B r ≤ M) ∧ IntegrableOn B (Ioi 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial A.C (t,x)| ≤ B ‖x‖ ∧
        ‖fderiv ℝ A.V (t,x) (1,0)‖ ≤ B ‖x‖) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => A.C (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖velocityJacobian A.V (t,x)‖ ≤ B ‖x‖) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, 2*‖velocityJacobian A.V (t,x)‖+
        |relativeMassResidual (fun w => (A.C w)⁻¹) A.V (t,x)| ≤ B ‖x‖) ∧
      eLpNorm B 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 ν ≤ ENNReal.ofReal (21*δ) ∧
      T*(eLpNorm B 4 ν).toReal^(4/3:ℝ) ≤ (21*δ)^(4/3:ℝ)  := by
  exact A.exact_parent_radial_inputs_of_upper_bounds (by norm_num) sol hWindow hδ radial
    (fun t x => ⟨(range t x).2.1.trans (by norm_num),
      by linarith only [(range t x).2.1,(range t x).2.2]⟩)

end ChaplyginBlowup.Acoustic
