import ChaplyginBlowup.FirstPacketParentInverseBudget
import ChaplyginBlowup.OuterClosedSoundVelocityRepresentatives
import ChaplyginBlowup.ClosedSoundEquationsAgreement

/-! The actual exact parent's closed input budget constructs physical
coefficient representatives with the same equation and Sobolev paths. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Helmholtz

/-- A single small-Mach gate controls both the velocity and sound speed.
The original bounds hold at the two endpoints as well. -/
theorem SeedMachStateBound.closed_subsonic_range
    {T μ Kstate : ℝ} {f : Flow} (bounds : SeedMachStateBound T μ Kstate f)
    (hK : 0 ≤ Kstate) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hSmall : Kstate*μ ≤ 1/4) :
    ∀ (t : Icc (0:ℝ) T) x,
      3/4 ≤ (f.ρ t x)⁻¹ ∧ (f.ρ t x)⁻¹ ≤ 5/4 ∧ ‖f.v t x‖ ≤ (1/2)*(f.ρ t x)⁻¹ := by
  intro t x
  have hSound : Kstate*μ^2 ≤ 1/4 := calc
    _ = (Kstate*μ)*μ := by ring
    _ ≤ Kstate*μ := mul_le_of_le_one_right (mul_nonneg hK hμ) hμ₁
    _ ≤ _ := hSmall
  have hc : |(f.ρ t x)⁻¹-1| ≤ 1/4 := by
    simpa only [Real.norm_eq_abs] using (bounds t x).2.trans hSound
  exact ⟨by linarith only [(abs_le.mp hc).1],
    by linarith only [(abs_le.mp hc).2],
    by linarith only [(abs_le.mp hc).1,(bounds t x).1.trans hSmall]⟩

/-- Construct the actual closed parent's representatives. Their equation,
closed Sobolev paths and strict state bounds all refer to the same f.
The global bounds and density contrast are fields of the output A. -/
theorem FirstOuterSeedParentInverseBudget.exists_physical_representatives
    {bLin b : ℕ} {f : Flow} {T Tseed μ Kstate δ freq R G Cw Cf C C₁ Pparent : ℝ}
    (budget : FirstOuterSeedParentInverseBudget bLin f T G Cw Cf C C₁ Pparent)
    (parent : FirstOuterSeedParentData Tseed freq R G b f)
    (hWindow : T ≤ Tseed) (bounds : SeedMachStateBound Tseed μ Kstate f)
    (hK : 0 ≤ Kstate) (hμ : 0 ≤ μ) (hμ₁ : μ ≤ 1) (hSmall : Kstate*μ ≤ 1/4)
    (radial : SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) f)
    (hδ : δ ≤ annularDensityThreshold*(3/4)/4) :
    ∃ (hT : 0 < T)
      (A : ClosedSoundVelocityRepresentatives hT (3/4)
        (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (Function.uncurry f.v)),
      Nonempty (ClosedBackgroundSobolevPath hT A.C 1) ∧
      Nonempty (ClosedBackgroundSobolevPath hT A.V 0) ∧
      SoundEquations (fun t x => A.V (t,x)) (fun t x => A.C (t,x)) T ∧
      ∀ (t : Icc (0:ℝ) T) x,
        3/4 ≤ A.C (t,x) ∧ A.C (t,x) ≤ 5/4 ∧ ‖A.V (t,x)‖ ≤ (1/2)*A.C (t,x) := by
  obtain ⟨hT,Bg,weak,rep,⟨Pc⟩,⟨Pv⟩,_caps⟩ := budget
  have smooth := parent.smooth.mono (prod_mono (Icc_subset_Icc_right hWindow) Subset.rfl)
  have range (t : Icc (0:ℝ) T) (x : Space) := bounds.closed_subsonic_range hK hμ hμ₁ hSmall
    ⟨t,⟨t.property.1,t.property.2.trans hWindow⟩⟩ x
  obtain ⟨B,meas,_mono,non,_integ,moments,gradients⟩ := radial
  obtain ⟨A⟩ := exists_closed_sound_velocity_representatives hT (by norm_num : (0:ℝ) < 3/4)
    smooth.snd smooth.fst Bg (weak 3) rep (fun t ht x => (range ⟨t,ht⟩ x).1)
    meas (fun r _ => non r)
    (fun t ht x _ => (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ (f.v t) x))).trans
      (gradients ⟨t,⟨ht.1.le,ht.2.le.trans hWindow⟩⟩ x))
    (le_self_add.trans (moments.trans (ENNReal.ofReal_le_ofReal hδ)))
  refine ⟨hT,A,⟨Pc.of_eqOn A.sound_eq⟩,⟨Pv.of_eqOn A.velocity_agree⟩,?_,?_⟩
  · exact ((solves_iff_sound_equations parent.solves.positiveTime parent.solves.smoothV
      parent.solves.smoothRho parent.solves.positiveRho).mp parent.solves).of_closed_eqOn
      hWindow A.sound_eq A.velocity_agree
  · intro t x
    simpa only [A.sound_eq (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩),
      A.velocity_agree (show ((t:ℝ),x) ∈ Icc 0 T ×ˢ (univ : Set Space) from ⟨t.property,mem_univ x⟩),
      Function.uncurry_apply_pair] using range t x

end ChaplyginBlowup.Seed
