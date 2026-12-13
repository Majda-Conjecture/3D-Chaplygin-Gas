import ChaplyginBlowup.JacobiOrdinaryMomentumC1Test
import ChaplyginBlowup.AcousticSkewCoefficientPath
import ChaplyginBlowup.MomentumTestTransport

/-! Convert the actual Jacobi momentum equation to a Lebesgue test
pairing, with the coefficient dictated by the relative mass residual. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Distributions RealInnerProductSpace ENNReal

namespace ChaplyginBlowup.Acoustic

private theorem soundWeightedTest_contDiff {T : ℝ} {c : SpaceTime → ℝ} {n : ℕ∞ω}
    (hc : ContDiffOn ℝ n c (slabInterior T))
    (φ : 𝓓(slabInterior T, Space)) (hn : n ≤ (∞ : ℕ∞ω)) :
    ContDiff ℝ n (fun z => c z • φ z) := by
  apply contDiff_iff_contDiffAt.2
  intro z
  by_cases hz : z ∈ (slabInterior T : Set SpaceTime)
  · exact (hc.smul (φ.contDiff.of_le hn).contDiffOn).contDiffAt
      ((slabInterior T).isOpen.mem_nhds hz)
  · have hNot : z ∉ tsupport (fun w => c w • φ w) :=
      fun h => hz (φ.tsupport_subset (tsupport_smul_subset_right c (φ : SpaceTime → Space) h))
    exact (contDiffAt_const (c := (0:Space))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hNot)

set_option maxHeartbeats 7600000 in
private theorem unweightedMomentum_of_soundWeightedTest {T : ℝ}
    {c : SpaceTime → ℝ} {v u H π : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (slabInterior T)) (hcm : Measurable c)
    (hPositive : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < c z)
    (φ : 𝓓(slabInterior T, Space))
    (hMomentum :
      (∫ z, ⟪u z,materialDerivative v (fun y => c y • φ y) z +
        relativeMassResidual (fun y => (c y)⁻¹) v z • (c z • φ z)⟫
        ∂slabMassMeasure T (fun z => (c z)⁻¹)) =
      ∫ z, ⟪velocityJacobian v z (u z)+π z-H z,c z • φ z⟫
        ∂slabMassMeasure T (fun z => (c z)⁻¹)) :
    (∫ z, ⟪u z,transportTest v φ z⟫ ∂slabVolume T) =
      ∫ z, ⟪velocityJacobian v z (u z)+π z-H z,φ z⟫ ∂slabVolume T := by
  let ρ (z : SpaceTime) := (c z)⁻¹
  let μ := slabVolume T
  let O := (slabInterior T : Set SpaceTime)
  have hO : MeasurableSet O := (slabInterior T).isOpen.measurableSet
  let ψ (z : SpaceTime) := c z • φ z
  have hψ (z : SpaceTime) : ψ z = c z • φ z := rfl
  have hder (z : SpaceTime) (hz : z ∈ O) :
      materialDerivative v (ψ : SpaceTime → Space) z =
        c z • materialDerivative v (φ : SpaceTime → Space) z+
          materialDerivative v c z • φ z := by
    have hcz := (hc.contDiffAt ((slabInterior T).isOpen.mem_nhds hz)).differentiableAt one_ne_zero
    have hφ := φ.contDiff.differentiable (by simp) z
    change fderiv ℝ (fun y => c y • φ y) z (1,v z) = _
    rw [fderiv_fun_smul hcz hφ,add_apply,smul_apply,smulRight_apply]
    rfl
  have hρm : AEMeasurable (ENNReal.ofReal ∘ ρ) μ :=
    (ENNReal.measurable_ofReal.comp hcm.inv).aemeasurable
  have hFin : ∀ᵐ z ∂μ, (ENNReal.ofReal ∘ ρ) z < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change (∫ z, ⟪u z,materialDerivative v (ψ : SpaceTime → Space) z+relativeMassResidual ρ v z • ψ z⟫
      ∂μ.withDensity (ENNReal.ofReal ∘ ρ)) =
    ∫ z, ⟪velocityJacobian v z (u z)+π z-H z,ψ z⟫
      ∂μ.withDensity (ENNReal.ofReal ∘ ρ) at hMomentum
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρm hFin,
    integral_withDensity_eq_integral_toReal_smul₀ hρm hFin] at hMomentum
  have hD : (fun z => ((ENNReal.ofReal ∘ ρ) z).toReal •
      ⟪u z,materialDerivative v (ψ : SpaceTime → Space) z+relativeMassResidual ρ v z • ψ z⟫) =ᵐ[μ]
      fun z => ⟪u z,transportTest v φ z⟫ := by
    filter_upwards [ae_restrict_mem hO] with z hz
    have hpos := hPositive z hz
    have hcz := (hc.contDiffAt ((slabInterior T).isOpen.mem_nhds hz)).differentiableAt one_ne_zero
    rw [Function.comp_apply,ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),hder z hz,hψ,
      relativeMassResidual_inv_sound hcz hpos.ne']
    simp only [transportTest,smul_eq_mul,inner_add_right,real_inner_smul_right]
    field_simp [hpos.ne'] <;> ring
  have hR : (fun z => ((ENNReal.ofReal ∘ ρ) z).toReal •
      ⟪velocityJacobian v z (u z)+π z-H z,ψ z⟫) =ᵐ[μ]
      fun z => ⟪velocityJacobian v z (u z)+π z-H z,φ z⟫ := by
    filter_upwards [ae_restrict_mem hO] with z hz
    have hpos := hPositive z hz
    simp only [Function.comp_apply,ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),ρ,hψ,
      smul_eq_mul,real_inner_smul_right,
      ← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]
  rwa [integral_congr_ae hD,integral_congr_ae hR] at hMomentum

theorem IsOrdinaryJacobiMomentum.unweighted_of_inverse_sound {T : ℝ}
    {c : SpaceTime → ℝ} {v u H π : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (slabInterior T)) (hcm : Measurable c)
    (hPositive : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < c z)
    (h : IsOrdinaryJacobiMomentum (T := T) v (fun z => (c z)⁻¹) 0 H u π)
    (φ : 𝓓(slabInterior T, Space)) :
    (∫ z, ⟪u z,transportTest v φ z⟫ ∂slabVolume T) =
      ∫ z, ⟪velocityJacobian v z (u z)+π z-H z,φ z⟫ ∂slabVolume T := by
  let ψ (z : SpaceTime) := c z • φ z
  have hS : tsupport ψ ⊆ tsupport (φ : SpaceTime → Space) := tsupport_smul_subset_right c _
  let θ : 𝓓(slabInterior T, Space) := ⟨ψ,soundWeightedTest_contDiff hc φ le_rfl,
    φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hS,hS.trans φ.tsupport_subset⟩
  apply unweightedMomentum_of_soundWeightedTest (hc.of_le (by simp)) hcm hPositive φ
  have hθ : (θ : SpaceTime → Space) = ψ := rfl
  have hEq := h θ
  simp only [hθ,ψ] at hEq
  simpa using hEq

/-- Test the same Jacobi momentum equation with the inverse-sound density
removed, using only first derivatives of the sound coefficient. -/
theorem IsOrdinaryJacobiMomentum.unweighted_of_inverse_sound_contDiffOne {T M : ℝ}
    {c : SpaceTime → ℝ} {v u H π : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (slabInterior T)) (hcm : Measurable c)
    (hPositive : ∀ z ∈ (slabInterior T : Set SpaceTime), 0 < c z)
    (h : IsOrdinaryJacobiMomentum (T := T) v (fun z => (c z)⁻¹) 0 H u π)
    (hμ : slabMassMeasure T (fun z => (c z)⁻¹) ≤ ENNReal.ofReal M • slabVolume T)
    (hv : MemLp v ∞ (slabMassMeasure T (fun z => (c z)⁻¹)))
    (hγ : MemLp (relativeMassResidual (fun z => (c z)⁻¹) v) ∞
      (slabMassMeasure T (fun z => (c z)⁻¹)))
    (hu : MemLp u 2 (slabMassMeasure T (fun z => (c z)⁻¹)))
    (hR : MemLp (fun z => velocityJacobian v z (u z)+π z-H z) 2
      (slabMassMeasure T (fun z => (c z)⁻¹)))
    (φ : 𝓓(slabInterior T, Space)) :
    (∫ z, ⟪u z,transportTest v φ z⟫ ∂slabVolume T) =
      ∫ z, ⟪velocityJacobian v z (u z)+π z-H z,φ z⟫ ∂slabVolume T := by
  let ψ (z : SpaceTime) := c z • φ z
  have hS : tsupport ψ ⊆ tsupport (φ : SpaceTime → Space) := tsupport_smul_subset_right c _
  have hK := φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ψ) hS
  have hψ : ContDiff ℝ 1 ψ := soundWeightedTest_contDiff hc φ (by simp)
  apply unweightedMomentum_of_soundWeightedTest hc hcm hPositive φ
  have hR' : MemLp (fun z => (velocityJacobian v z - (0:ℝ) • 1) (u z) + π z - H z) 2
      (slabMassMeasure T (fun z => (c z)⁻¹)) := by simpa using hR
  simpa using h.test_contDiffOne hμ hv hγ hu hR' hψ hK (hS.trans φ.tsupport_subset)

end ChaplyginBlowup.Acoustic
