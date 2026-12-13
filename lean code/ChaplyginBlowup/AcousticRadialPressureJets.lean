import ChaplyginBlowup.AcousticRadialWeightedSources
import ChaplyginBlowup.AcousticRadialMassProjection
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-! The radial pressure and mass feedback for finite weak jet families.
The remaining spatial-weight contributions use the ordinary bound in
AcousticConjugatingSources. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 2600000 in
/-- The physical radial pressure jet uses the actual velocity skew
and needs only joint continuity of the first spatial derivatives. -/
theorem exists_radial_acoustic_pressure_jets_of_contDiffOne {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I) {ρ : ℝ → Space → ℝ}
    (hρ₀ : ∀ t, 0 < ρ t 0) (mρ : Measurable (Function.uncurry ρ))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (U : A → Variables ℝ) (hU : ∀ i, (U i).Sobolev τ)
    (hkin : ∀ᵐ t ∂τ, MemLp (fun x => familyKinetic U (t,x)) 2 volume)
    {v : SpaceTime → Space} {γ : SpaceTime → ℝ}
    {B : ℝ → ℝ} {b : ℝ} (hB : ∀ r, 0 ≤ B r) (hb : ∀ r ≥ 0, B r ≤ b) :
    let O := I ×ˢ (univ : Set Space)
    let p := fun i z => 2*γ z*(U i).p z
    let J := fun i z => -(velocitySkew v z) ((U i).q z)
    ContDiffOn ℝ 1 v O → ContinuousOn γ O →
    (∀ z ∈ O, ‖velocityJacobian v z‖ ≤ B ‖z.2‖ ∧ ‖γ z‖ ≤ B ‖z.2‖) →
    ∃ S : A → Variables ℝ,
      (∀ i, (S i).p = extendTime I (p i) ∧ (S i).Sobolev τ ∧
        IsMassSource τ ρ (extendTime I (J i)) (S i) ∧ IsMassSource τ ρ (J i) (S i) ∧
        AEStronglyMeasurable (extendTime I (J i)) (τ.prod volume)) ∧
      (∀ z, componentNorm (fun i => extendTime I (J i)) z ≤ 2*B ‖z.2‖*‖familyKinetic U z‖) ∧
      ∀ z, componentNorm (fun i => (S i).p) z ≤ 2*B ‖z.2‖*‖familyKinetic U z‖ := by
  intro O p J hv hγ hcoef
  have hO : IsOpen O := hI.prod isOpen_univ
  have hJac : ContinuousOn (velocityJacobian v) O := by
    have h := ((hv.fderiv_of_isOpen hO (m := 0) (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ Space))).continuousOn
    apply h.congr
    rintro ⟨t,x⟩ hz
    exact (((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv
  let adj : (Space →L[ℝ] Space) ≃ₗᵢ[ℝ] (Space →L[ℝ] Space) := ContinuousLinearMap.adjoint
  have hSkew : ContinuousOn (velocitySkew v) O := hJac.sub (adj.continuous.comp_continuousOn hJac)
  have mO : AEStronglyMeasurable (velocitySkew v) (τ.prod volume) :=
    continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ hSkew
  have mγ : AEStronglyMeasurable γ (τ.prod volume) :=
    continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ hγ
  have mJ (i : A) : AEStronglyMeasurable (J i) (τ.prod volume) :=
    (((ContinuousLinearMap.apply ℝ Space).flip).aestronglyMeasurable_comp₂ mO (hU i).q_meas).neg
  have mp (i : A) : AEStronglyMeasurable (p i) (τ.prod volume) :=
    (aestronglyMeasurable_const.mul mγ).mul (hU i).p_meas
  have hrate (z : SpaceTime) : 0 ≤ 2*B ‖z.2‖ := mul_nonneg (by norm_num) (hB _)
  have bJ (z : SpaceTime) (hz : z ∈ O) :
      componentNorm J z ≤ 2*B ‖z.2‖*‖familyKinetic U z‖ := by
    apply componentNorm_rate J U (hrate z)
    intro i
    change ‖-(velocitySkew v z) ((U i).q z)‖ ≤ _
    rw [norm_neg]
    have hΩ := (velocitySkew_norm v z).trans (mul_le_mul_of_nonneg_left (hcoef z hz).1 (by norm_num : (0:ℝ) ≤ 2))
    exact ((velocitySkew v z).le_opNorm ((U i).q z)).trans
      (mul_le_mul hΩ ((U i).q_le_kinetic z) (norm_nonneg _) (hrate z))
  have bp (z : SpaceTime) (hz : z ∈ O) :
      componentNorm p z ≤ 2*B ‖z.2‖*‖familyKinetic U z‖ := by
    apply componentNorm_rate p U (hrate z)
    intro i
    change ‖2*γ z*(U i).p z‖ ≤ _
    rw [norm_mul,norm_mul,show ‖(2:ℝ)‖ = 2 by norm_num [Real.norm_eq_abs]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hcoef z hz).2 (by norm_num))
      ((U i).p_le_kinetic z) (norm_nonneg _) (hrate z)
  exact exists_time_radial_mass_source hI.measurableSet τ hτ hρ₀ mρ hρ U p J mp mJ
    (by norm_num) hB hb bJ bp hkin


theorem exists_radial_acoustic_pressure_jets {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I) {ρ : ℝ → Space → ℝ}
    (hρ₀ : ∀ t, 0 < ρ t 0) (mρ : Measurable (Function.uncurry ρ))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (U : A → Variables ℝ) (hU : ∀ i, (U i).Sobolev τ)
    (hkin : ∀ᵐ t ∂τ, MemLp (fun x => familyKinetic U (t,x)) 2 volume)
    {v : SpaceTime → Space} {γ : SpaceTime → ℝ}
    {B : ℝ → ℝ} {b : ℝ} (hB : ∀ r, 0 ≤ B r) (hb : ∀ r ≥ 0, B r ≤ b) :
    let O := I ×ˢ (univ : Set Space)
    let p := fun i z => 2*γ z*(U i).p z
    let J := fun i z => -(velocitySkew v z) ((U i).q z)
    ContDiffOn ℝ ∞ v O → ContinuousOn γ O →
    (∀ z ∈ O, ‖velocityJacobian v z‖ ≤ B ‖z.2‖ ∧ ‖γ z‖ ≤ B ‖z.2‖) →
    ∃ S : A → Variables ℝ,
      (∀ i, (S i).p = extendTime I (p i) ∧ (S i).Sobolev τ ∧
        IsMassSource τ ρ (extendTime I (J i)) (S i) ∧ IsMassSource τ ρ (J i) (S i) ∧
        AEStronglyMeasurable (extendTime I (J i)) (τ.prod volume)) ∧
      (∀ z, componentNorm (fun i => extendTime I (J i)) z ≤ 2*B ‖z.2‖*‖familyKinetic U z‖) ∧
      ∀ z, componentNorm (fun i => (S i).p) z ≤ 2*B ‖z.2‖*‖familyKinetic U z‖ := by
  intro O p J hv hγ hcoef
  exact exists_radial_acoustic_pressure_jets_of_contDiffOne hI τ hτ hρ₀ mρ hρ U hU hkin hB hb
    (hv.of_le (by simp)) hγ hcoef

end ChaplyginBlowup.Acoustic
