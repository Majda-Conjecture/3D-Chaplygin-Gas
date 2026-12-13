import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.AcousticCommutatorPotentials

/-! Radial source terms of the same differential order for the variable-density potential.
The skew-symmetric part of the velocity Jacobian gives the vector source for the pressure, and the mass residual gives the scalar source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Helmholtz

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 1800000 in
/-- Select the actual weighted potentials for the two radial source terms.
Outside the test interval their raw representatives are set to zero. -/
theorem exists_radial_weighted_acoustic_source {I : Set ℝ} (hI : IsOpen I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I) {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (mρ : Measurable (Function.uncurry ρ))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    {v : SpaceTime → Space} {γ : SpaceTime → ℝ} (B : ℝ → ℝ) (hB : ∀ r, 0 ≤ B r)
    {b : ℝ} (hb : ∀ r ≥ 0, B r ≤ b) (U : A → Variables ℝ)
    (hU : ∀ i, (U i).Sobolev τ) (hkin : ∀ i, ∀ᵐ t ∂τ, MemLp (fun x => (U i).kinetic (t,x)) 2 volume) :
    let O := I ×ˢ (univ : Set Space)
    let p₀ := fun i z => 2 * γ z * (U i).p z
    let J₀ := fun i z => -(velocitySkew v z) ((U i).q z)
    let p := fun i => extendTime I (p₀ i)
    let J := fun i => extendTime I (J₀ i)
    ContDiffOn ℝ ∞ v O → ContinuousOn γ O → (∀ i, ContinuousOn (U i).q O) →
    (∀ z ∈ O, ‖velocityJacobian v z‖ ≤ B ‖z.2‖ ∧ ‖γ z‖ ≤ B ‖z.2‖) →
    ∃ S : A → Variables ℝ,
      (∀ i, (S i).p = p i ∧ EqOn (S i).p (p₀ i) O ∧ (S i).Sobolev τ ∧
        IsMassSource τ ρ (J i) (S i) ∧ IsMassSource τ ρ (J₀ i) (S i) ∧
        AEStronglyMeasurable (J i) (τ.prod volume)) ∧
      (∀ z, componentNorm J z ≤ 2 * B ‖z.2‖ * ‖familyKinetic U z‖) ∧
      (∀ z, componentNorm (fun i => (S i).p) z ≤ 2 * B ‖z.2‖ * ‖familyKinetic U z‖) := by
  intro O p₀ J₀ p J hv hγ hq hcoef
  have hO : IsOpen O := hI.prod isOpen_univ
  have hk (z : SpaceTime) : 0 ≤ 2*B ‖z.2‖ := mul_nonneg (by norm_num) (hB _)
  have bJ₀ (z : SpaceTime) (hz : z ∈ O) (i : A) : ‖J₀ i z‖ ≤ 2*B ‖z.2‖*(U i).kinetic z := by
    have hΩ := (velocitySkew_norm v z).trans (mul_le_mul_of_nonneg_left (hcoef z hz).1 (by norm_num : (0:ℝ) ≤ 2))
    change ‖-(velocitySkew v z) ((U i).q z)‖ ≤ _
    rw [norm_neg]
    exact ((velocitySkew v z).le_opNorm ((U i).q z)).trans
      (mul_le_mul hΩ ((U i).q_le_kinetic z) (norm_nonneg _) (hk z))
  have bP₀ (z : SpaceTime) (hz : z ∈ O) (i : A) : ‖p₀ i z‖ ≤ 2*B ‖z.2‖*(U i).kinetic z := by
    change ‖2 * γ z * (U i).p z‖ ≤ _
    rw [norm_mul,norm_mul,show ‖(2:ℝ)‖ = 2 by norm_num [Real.norm_eq_abs]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hcoef z hz).2 (by norm_num))
      ((U i).p_le_kinetic z) (norm_nonneg _) (hk z)
  have bJ (z : SpaceTime) (i : A) : ‖J i z‖ ≤ 2*B ‖z.2‖*(U i).kinetic z := by
    by_cases hz : z.1 ∈ I
    · simpa only [J,extendTime,indicator_of_mem (show z ∈ Prod.fst ⁻¹' I from hz)] using bJ₀ z ⟨hz,mem_univ _⟩ i
    · simp only [J,extendTime,indicator_of_notMem (show z ∉ Prod.fst ⁻¹' I from hz),norm_zero]
      exact mul_nonneg (hk z) (Real.sqrt_nonneg _)
  have bP (z : SpaceTime) (i : A) : ‖p i z‖ ≤ 2*B ‖z.2‖*(U i).kinetic z := by
    by_cases hz : z.1 ∈ I
    · simpa only [p,extendTime,indicator_of_mem (show z ∈ Prod.fst ⁻¹' I from hz)] using bP₀ z ⟨hz,mem_univ _⟩ i
    · simp only [p,extendTime,indicator_of_notMem (show z ∉ Prod.fst ⁻¹' I from hz),norm_zero]
      exact mul_nonneg (hk z) (Real.sqrt_nonneg _)
  have mJ (i : A) : AEStronglyMeasurable (J i) (τ.prod volume) := by
    have hJ₀ : ContinuousOn (J₀ i) O :=
      (((velocitySkew_contDiffOn hO hv).continuousOn).clm_apply (hq i)).neg
    exact (continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ hJ₀).indicator
      (hI.measurableSet.preimage measurable_fst)
  have mp (i : A) : AEStronglyMeasurable (p i) (τ.prod volume) := by
    have hg := continuousOn_time_cylinder_aestronglyMeasurable hI.measurableSet hτ hγ
    exact ((aestronglyMeasurable_const.mul hg).mul (hU i).p_meas).indicator
      (hI.measurableSet.preimage measurable_fst)
  have hJ (i : A) : ∀ᵐ t ∂τ, MemLp (fun x => J i (t,x)) 2 volume := by
    filter_upwards [(mJ i).prodMk_left,hkin i] with t ht hti
    apply (hti.const_smul (2*b)).mono' ht
    refine Eventually.of_forall fun x => (bJ (t,x) i).trans ?_
    change 2 * B ‖x‖ * (U i).kinetic (t,x) ≤ 2*b*(U i).kinetic (t,x)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _ (norm_nonneg _)) (by norm_num))
      (Real.sqrt_nonneg _)
  obtain ⟨S,hS⟩ := exists_family_mass_source τ h₀ mρ hρ p J mp mJ hJ
  refine ⟨S,?_,(fun z => componentNorm_rate J U (hk z) (bJ z)),?_⟩
  · intro i
    obtain ⟨ep,hSS,hSM⟩ := hS i
    have eJ : J i =ᵐ[τ.prod volume] J₀ i := by
      filter_upwards [ae_on_time_cylinder hI.measurableSet hτ] with z hz
      exact indicator_of_mem (show z ∈ Prod.fst ⁻¹' I from hz.1) (J₀ i)
    exact ⟨ep,(fun _ hz => (congrFun ep _).trans
      (indicator_of_mem (show _ ∈ Prod.fst ⁻¹' I from hz.1) (p₀ i))),
      hSS,hSM,hSM.congr_raw eJ,mJ i⟩
  · intro z
    simpa only [fun i => (hS i).1] using componentNorm_rate p U (hk z) (bP z)

end ChaplyginBlowup.Acoustic
