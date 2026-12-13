import ChaplyginBlowup.AcousticWeakStrong
import ChaplyginBlowup.AcousticDifference
import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticWeightedCoefficientTransport

/-! Recover the physical mass remainder from the same weak acoustic
solution without differentiating the background in time at high order. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem WeakBalanceOn.source_ae_eq {I : Set ℝ} (hI : IsOpen I)
    {u b d : SpaceTime → ℝ} {A : SpaceTime → Space}
    (hb : LocallyIntegrableOn b (I ×ˢ (univ : Set Space)) volume)
    (hd : LocallyIntegrableOn d (I ×ˢ (univ : Set Space)) volume)
    (hB : WeakBalanceOn I u A b) (hD : WeakBalanceOn I u A d) :
    b =ᵐ[(volume : Measure SpaceTime).restrict (I ×ˢ (univ : Set Space))] d := by
  let O := I ×ˢ (univ : Set Space)
  have hO : IsOpen O := hI.prod isOpen_univ
  let r (z : SpaceTime) := b z-d z
  have hr : LocallyIntegrableOn r O volume := hb.sub hd
  have hTest (φ : SpaceTime → ℝ) (hφ : ContDiff ℝ ∞ φ) (hK : HasCompactSupport φ)
      (hSupp : tsupport φ ⊆ O) : (∫ z, φ z • r z) = 0 := by
    have hTime : tsupport φ ⊆ Prod.fst ⁻¹' I := fun z hz => (hSupp hz).1
    have h := ((hB.sub hD) φ hφ hK hTime).2
    simpa only [r,balanceTest,Pi.sub_apply,sub_self,zero_mul,inner_zero_left,sub_zero,
      zero_add,smul_eq_mul,mul_comm] using h
  have hDiff : ∀ᵐ z ∂(volume : Measure SpaceTime), z ∈ O → b z = d z :=
    (hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hr hTest).mono fun z hz hMem =>
      sub_eq_zero.mp (hz hMem)
  exact (ae_restrict_iff' hO.measurableSet).2 hDiff

set_option maxHeartbeats 6500000 in
theorem AcousticDriveSolution.weightedMassRemainder_ae {T a R : ℝ} {hT : 0 < T}
    {c f F : SpaceTime → ℝ} {v K u : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v F K)
    (hc : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    (hC : ∀ z ∈ (Ioo 0 T ×ˢ (univ : Set Space)), c z ≠ 0) :
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let χ := conjugatingWeight a R
    let p := Y.state.p
    let q := Y.state.q
    let A (z : SpaceTime) := vectorFlux (c z) (v z) (q z) (p z)
    let b (z : SpaceTime) := Y.source.p z+2*γ z*p z
    let d (z : SpaceTime) := weightedScalarBase a R c f u z+weightedScalarOperator a R c γ v z (p z,q z)
    MemLp b 2 (slabVolume T) → MemLp d 2 (slabVolume T) →
    WeakBalanceOn (Ioo 0 T) p A d →
    (fun z => c z*b z+timePartial c z*p z-⟪spatialGradient c z,A z⟫-
        spatialDivergence v z*(c z*p z)) =ᵐ[slabVolume T]
      (fun z => (c z)⁻¹*χ z.2*f z-⟪g z,u z⟫-⟪g z,q z⟫-
        (c z)⁻¹*⟪spatialGradient c z,q z⟫+(⟪v z,g z⟫+γ z)*(c z*p z)) := by
  intro γ g χ p q A b d hB hD hEq
  let O := Ioo 0 T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hBr : MemLp b 2 ((volume : Measure SpaceTime).restrict O) := hB
  have hDr : MemLp d 2 ((volume : Measure SpaceTime).restrict O) := hD
  have hBOn : LocallyIntegrableOn b O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hBr.locallyIntegrable (by norm_num))
  have hDOn : LocallyIntegrableOn d O volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hDr.locallyIntegrable (by norm_num))
  have hEq' : b =ᵐ[slabVolume T] d :=
    WeakBalanceOn.source_ae_eq isOpen_Ioo hBOn hDOn Y.mass_equation hEq
  have hMem : ∀ᵐ z ∂slabVolume T, z ∈ O := ae_restrict_mem hO.measurableSet
  filter_upwards [hEq',hMem] with z hz hZ
  have hcz := (hc.contDiffAt (hO.mem_nhds hZ)).differentiableAt (by simp)
  rw [hz]
  exact weightedAcoustic_massMaterialRemainder_eq a R hcz (hC z hZ) rfl (p z) (q z)

end ChaplyginBlowup.Acoustic
