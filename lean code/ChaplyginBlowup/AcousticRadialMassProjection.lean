import ChaplyginBlowup.AcousticCommutatorPotentials

/-! Project a finite family of physical sources, with a joint radial
bound imposed on the vector sources before taking potentials. The result
also applies to measurable representatives of weak spatial derivatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

theorem exists_radial_mass_source_of_measurable_family (τ : Measure ℝ) [SFinite τ]
    {ρ : ℝ → Space → ℝ}
    (hρ₀ : ∀ t, 0 < ρ t 0) (mρ : Measurable (Function.uncurry ρ))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (U : A → Variables ℝ) (p : A → SpaceTime → ℝ) (J : A → SpaceTime → Space)
    (mp : ∀ i, AEStronglyMeasurable (p i) (τ.prod volume))
    (mJ : ∀ i, AEStronglyMeasurable (J i) (τ.prod volume))
    {B : ℝ → ℝ} {amp b : ℝ} (hamp : 0 ≤ amp) (hB : ∀ r ≥ 0, B r ≤ b)
    (hJ : ∀ z, componentNorm J z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖)
    (hp : ∀ z, componentNorm p z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖)
    (hkin : ∀ᵐ t ∂τ, MemLp (fun x => familyKinetic U (t,x)) 2 volume) :
    ∃ S : A → Variables ℝ,
      (∀ i, (S i).p = p i ∧ (S i).Sobolev τ ∧ IsMassSource τ ρ (J i) (S i)) ∧
      ∀ z, componentNorm (fun i => (S i).p) z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖ := by
  have hL2 (i : A) : ∀ᵐ t ∂τ, MemLp (fun x => J i (t,x)) 2 volume := by
    filter_upwards [(mJ i).prodMk_left,hkin] with t hm ht
    apply (ht.const_smul (amp*b)).mono' hm
    refine Eventually.of_forall fun x => (norm_le_componentNorm J i (t,x)).trans ((hJ (t,x)).trans ?_)
    change amp*B ‖x‖*‖familyKinetic U (t,x)‖ ≤ (amp*b)*familyKinetic U (t,x)
    have hU : 0 ≤ familyKinetic U (t,x) := componentNorm_nonneg _ _
    rw [Real.norm_of_nonneg hU]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB _ (norm_nonneg _)) hamp) hU
  obtain ⟨S,hS⟩ := exists_family_mass_source τ hρ₀ mρ hρ p J mp mJ hL2
  refine ⟨S,hS,?_⟩
  intro z
  have he : (fun i => (S i).p) = p := funext fun i => (hS i).1
  rw [he]
  exact hp z

set_option maxHeartbeats 2100000 in
theorem exists_time_radial_mass_source {I : Set ℝ} (hI : MeasurableSet I)
    (τ : Measure ℝ) [SFinite τ] (hτ : ∀ᵐ t ∂τ, t ∈ I) {ρ : ℝ → Space → ℝ}
    (hρ₀ : ∀ t, 0 < ρ t 0) (mρ : Measurable (Function.uncurry ρ))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (U : A → Variables ℝ) (p : A → SpaceTime → ℝ) (J : A → SpaceTime → Space)
    (mp : ∀ i, AEStronglyMeasurable (p i) (τ.prod volume))
    (mJ : ∀ i, AEStronglyMeasurable (J i) (τ.prod volume))
    {B : ℝ → ℝ} {amp b : ℝ} (hamp : 0 ≤ amp)
    (hB : ∀ r, 0 ≤ B r) (hBound : ∀ r ≥ 0, B r ≤ b)
    (hJ : ∀ z ∈ I ×ˢ (univ : Set Space), componentNorm J z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖)
    (hp : ∀ z ∈ I ×ˢ (univ : Set Space), componentNorm p z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖)
    (hkin : ∀ᵐ t ∂τ, MemLp (fun x => familyKinetic U (t,x)) 2 volume) :
    let J' i := extendTime I (J i)
    ∃ S : A → Variables ℝ,
      (∀ i, (S i).p = extendTime I (p i) ∧ (S i).Sobolev τ ∧
        IsMassSource τ ρ (J' i) (S i) ∧ IsMassSource τ ρ (J i) (S i) ∧
        AEStronglyMeasurable (J' i) (τ.prod volume)) ∧
      (∀ z, componentNorm J' z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖) ∧
      ∀ z, componentNorm (fun i => (S i).p) z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖ := by
  intro J'
  have hExtend {E : Type} [NormedAddCommGroup E] (D : A → SpaceTime → E)
      (hd : ∀ z ∈ I ×ˢ (univ : Set Space), componentNorm D z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖) :
      ∀ z, componentNorm (fun i => extendTime I (D i)) z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖ := by
    intro z
    by_cases hz : z.1 ∈ I
    · have he (i : A) : extendTime I (D i) z = D i z :=
        indicator_of_mem (show z ∈ Prod.fst ⁻¹' I from hz) _
      simpa only [componentNorm,he] using hd z ⟨hz,mem_univ _⟩
    · have he (i : A) : extendTime I (D i) z = 0 :=
        indicator_of_notMem (show z ∉ Prod.fst ⁻¹' I from hz) _
      simp only [componentNorm,he,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,Real.sqrt_zero]
      exact mul_nonneg (mul_nonneg hamp (hB _)) (norm_nonneg _)
  have mp' (i : A) := (mp i).indicator (hI.preimage measurable_fst)
  have mJ' (i : A) := (mJ i).indicator (hI.preimage measurable_fst)
  obtain ⟨S,hS,hsp⟩ := exists_radial_mass_source_of_measurable_family τ hρ₀ mρ hρ U
    (fun i => extendTime I (p i)) J' mp' mJ' hamp hBound (hExtend J hJ) (hExtend p hp) hkin
  refine ⟨S,?_,hExtend J hJ,hsp⟩
  intro i
  have hEq : J' i =ᵐ[τ.prod volume] J i := by
    filter_upwards [ae_on_time_cylinder hI hτ] with z hz
    exact indicator_of_mem (show z ∈ Prod.fst ⁻¹' I from hz.1) _
  obtain ⟨e,hSS,hM⟩ := hS i
  exact ⟨e,hSS,hM,hM.congr_raw hEq,mJ' i⟩

end ChaplyginBlowup.Acoustic
