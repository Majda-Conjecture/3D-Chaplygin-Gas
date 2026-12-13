import ChaplyginBlowup.JacobiSlabOperators

/-! The actual Eulerian bounded coefficients used in ordinary pressure recovery. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic


private theorem physicalSlab_memLp_of_continuousOn_bounded {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {ρ : SpaceTime → ℝ} {F : SpaceTime → E} {C : ℝ}
    (hF : ContinuousOn F (Ioo 0 T ×ˢ (univ : Set Space)))
    (hBound : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space), ‖F z‖ ≤ C) :
    MemLp F ∞ (slabMassMeasure T ρ) := by
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hs : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have ht : ∀ᵐ z ∂slabVolume T, z ∈ S := ae_restrict_mem (μ := (volume : Measure SpaceTime)) hs
  have hν : slabMassMeasure T ρ ≪ slabVolume T := withDensity_absolutelyContinuous _ _
  have ha : AEStronglyMeasurable F (slabVolume T) := hF.aestronglyMeasurable hs
  exact memLp_top_of_bound (ha.mono_ac hν) C (hν.ae_le (ht.mono hBound))

set_option maxHeartbeats 1000000 in
private theorem jacobiDriftCoefficients_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure SpaceTime) (I : E) (A : SpaceTime → E) (g b : SpaceTime → ℝ)
    (hA : MemLp A ∞ μ) (hg : MemLp g ∞ μ) (hb : MemLp b ∞ μ) :
    MemLp (fun y => A y - g y • I - b y • I) ∞ μ ∧
    MemLp (fun y => A y + A y - (g y • I + g y • I + b y • I)) ∞ μ := by
  let C : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  have hgI : MemLp (fun y => g y • I) ∞ μ := C.comp_memLp' hg
  have hbI : MemLp (fun y => b y • I) ∞ μ := C.comp_memLp' hb
  exact ⟨(hA.sub hgI).sub hbI,(hA.add hA).sub ((hgI.add hgI).add hbI)⟩

set_option maxHeartbeats 4100000 in
theorem jacobiPhysicalBoundedCoefficients_of_contDiffTwo {T : ℝ}
    {U : Set SpaceTime} (hU : IsOpen U) (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v U) (hρ : ContDiffOn ℝ 2 ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y)
    (hYX : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift X (flowLift Y y) = y)
    {Kv Kγ b₀ : ℝ}
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ Kv)
    (hγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Kγ)
    (hbm : AEStronglyMeasurable b (slabVolume T)) (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀) :
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    MemLp (velocityJacobian v) ∞ μ ∧ MemLp (fun y => γ y / 2) ∞ μ ∧
      MemLp (fun y => velocityJacobian v y - (γ y / 2) • 1 - b y • 1) ∞ μ ∧
      MemLp (fun y => velocityJacobian v y + velocityJacobian v y -
        ((γ y / 2) • 1 + (γ y / 2) • 1 + b y • 1)) ∞ μ := by
  intro γ μ
  let S := Ioo 0 T ×ˢ (univ : Set Space)
  have hν : μ ≪ slabVolume T := withDensity_absolutelyContinuous _ _
  have hF : ∀ y ∈ S, ‖velocityJacobian v y‖ ≤ Kv ∧ |γ y| ≤ Kγ := by
    intro y hy
    have h := hYX y hy
    have ht := Ioo_subset_Icc_self hy.1
    have hAv := hA (flowLift Y y) ⟨ht, mem_univ _⟩
    have hγv := hγ y.1 ht (Y y)
    change |γ (flowLift X (flowLift Y y))| ≤ Kγ at hγv
    rw [h] at hAv hγv
    exact ⟨hAv,hγv⟩
  have hAv : MemLp (velocityJacobian v) ∞ μ :=
    physicalSlab_memLp_of_continuousOn_bounded ((velocityJacobian_contDiffOn_one_of_two hU hv).continuousOn.mono hUs)
      (fun y hy => (hF y hy).1)
  have hγs : MemLp (fun y => γ y / 2) ∞ μ := by
    have hΓ := relativeMassResidual_contDiffOn_one_of_two hU hρ hv (fun y hy => (hρpos y hy).ne')
    refine physicalSlab_memLp_of_continuousOn_bounded (C := Kγ / 2)
      ((hΓ.continuousOn.div_const 2).mono hUs) ?_
    intro y hy
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (hF y hy).2 (by norm_num)
  have hb' : MemLp b ∞ μ :=
    memLp_top_of_bound (hbm.mono_ac hν) b₀
      (hν.ae_le (hb.mono fun y hy => by simpa only [Real.norm_eq_abs] using hy))
  exact ⟨hAv,hγs,jacobiDriftCoefficients_memLp μ 1 (velocityJacobian v) (fun y => γ y / 2) b hAv hγs hb'⟩

theorem jacobiPhysicalBoundedCoefficients {T : ℝ}
    {U : Set SpaceTime} (hU : IsOpen U) (hUs : Ioo 0 T ×ˢ (univ : Set Space) ⊆ U)
    {X Y v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ ∞ v U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρpos : ∀ y ∈ U, 0 < ρ y)
    (hYX : ∀ y ∈ Ioo 0 T ×ˢ (univ : Set Space), flowLift X (flowLift Y y) = y)
    {Kv Kγ b₀ : ℝ}
    (hA : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖velocityJacobian v (flowLift X z)‖ ≤ Kv)
    (hγ : ∀ t ∈ Icc 0 T, ∀ a, |relativeMassResidual ρ v (flowLift X (t,a))| ≤ Kγ)
    (hbm : AEStronglyMeasurable b (slabVolume T)) (hb : ∀ᵐ y ∂slabVolume T, |b y| ≤ b₀) :
    let γ := relativeMassResidual ρ v
    let μ := slabMassMeasure T ρ
    MemLp (velocityJacobian v) ∞ μ ∧ MemLp (fun y => γ y / 2) ∞ μ ∧
      MemLp (fun y => velocityJacobian v y - (γ y / 2) • 1 - b y • 1) ∞ μ ∧
      MemLp (fun y => velocityJacobian v y + velocityJacobian v y -
        ((γ y / 2) • 1 + (γ y / 2) • 1 + b y • 1)) ∞ μ :=
  jacobiPhysicalBoundedCoefficients_of_contDiffTwo hU hUs
    (hv.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) (hρ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hρpos hYX hA hγ hbm hb

end ChaplyginBlowup.Acoustic
