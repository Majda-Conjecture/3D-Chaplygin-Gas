import ChaplyginBlowup.AcousticSourcePotentialPath
import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.ProductL2Slices
import ChaplyginBlowup.SpacetimeRepresentative

/-! These representatives give the same spatial L² trace at every time
and the actual L⁶ potential almost everywhere in spacetime. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Helmholtz

open ChaplyginBlowup.Dyadic

theorem exists_joint_potentialOf {ι : Type*} [MeasurableSpace ι] (τ : Measure ι)
    {g : ι → gradientSpace (volume : Measure Space)} (hg : AEStronglyMeasurable g τ) :
    ∃ P : ι × Space → ℝ, StronglyMeasurable P ∧
      ∀ᵐ t ∂τ, (fun x => P (t,x)) =ᵐ[volume] potentialOf (g t) := by
  obtain ⟨R,hR,hRep⟩ := exists_scalar_representative τ
    (radialPotential_continuous.comp_aestronglyMeasurable hg)
  let P (z : ι × Space) := R z * ‖z.2‖
  refine ⟨P,hR.mul (continuous_norm.stronglyMeasurable.comp_measurable measurable_snd),?_⟩
  have h₀ : ∀ᵐ x ∂(volume : Measure Space), x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hRep] with t ht
  filter_upwards [ht,radialPotential_ae (g t),h₀] with x h₁ h₂ h₃
  change R (t,x)*‖x‖ = _
  rw [h₁,h₂,div_mul_cancel₀ _ (norm_ne_zero_iff.2 h₃)]

end ChaplyginBlowup.Helmholtz

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 2600000 in
theorem exists_joint_energyTrace_representative {T : ℝ} (hT : 0 ≤ T) (U : Trace T EnergySpace) :
    let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
    ∃ P : SpaceTime → AcousticFibre,
      P =ᵐ[(timeMeasure T).prod volume] e.symm (traceToLp hT U) ∧
      ∀ t, (fun x => P (t,x)) =ᵐ[volume] ((traceExtension hT U t : EnergySpace) : Space → AcousticFibre) := by
  classical
  intro e
  let f : ℝ → EnergySpace := traceExtension hT U
  let A := e.symm (traceToLp hT U)
  let Good (t : ℝ) : Prop := (fun x => A (t,x)) =ᵐ[volume] (f t : Space → AcousticFibre)
  let P (z : SpaceTime) := if Good z.1 then A z else f z.1 z.2
  have hSlice : ∀ᵐ t ∂timeMeasure T, Good t := by
    have hRep := productL2Slices_ae A
    change ∀ᵐ t ∂timeMeasure T, ((e A) t : Space → AcousticFibre) =ᵐ[volume] fun x => A (t,x) at hRep
    rw [show e A = traceToLp hT U from e.apply_symm_apply _] at hRep
    filter_upwards [traceToLp_ae hT U,hRep] with t ht ha
    rw [ht] at ha
    exact ha.symm
  have hP : P =ᵐ[(timeMeasure T).prod volume] A := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := timeMeasure T)
      (ν := (volume : Measure Space))).ae hSlice] with z hz
    exact if_pos hz
  refine ⟨P,hP,?_⟩
  intro t
  by_cases h : Good t
  · have hA : (fun x => A (t,x)) =ᵐ[volume] (f t : Space → AcousticFibre) := h
    filter_upwards [hA] with x hx
    exact (if_pos h).trans hx
  · exact Eventually.of_forall fun x => if_neg h

end ChaplyginBlowup.Acoustic
