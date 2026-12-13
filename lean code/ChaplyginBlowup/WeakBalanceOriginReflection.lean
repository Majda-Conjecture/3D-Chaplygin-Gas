import ChaplyginBlowup.SoundReflection
import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.SoundEnergyReflection

/-! Reflect a weak scalar conservation equation by the same physical
change of variables in every compactly supported test. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private def spaceTimeOriginHomeomorph : SpaceTime ≃ₜ SpaceTime :=
  (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg Space)

private theorem soundSpaceReflect_twice (z : SpaceTime) :
    soundSpaceReflect (soundSpaceReflect z) = z := by
  rcases z with ⟨t,x⟩
  simp only [soundSpaceReflect_apply,neg_neg]

private theorem reflected_test_derivatives (φ : SpaceTime → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : SpaceTime) :
    timePartial (φ ∘ soundSpaceReflect) (soundSpaceReflect z) = timePartial φ z ∧
    spatialGradient (φ ∘ soundSpaceReflect) (soundSpaceReflect z) = -spatialGradient φ z := by
  have hd : DifferentiableAt ℝ φ z := hφ.differentiable (by simp) z
  have hd₁ : HasFDerivAt φ (fderiv ℝ φ z) (soundSpaceReflect (soundSpaceReflect z)) := by
    rw [soundSpaceReflect_twice]
    exact hd.hasFDerivAt
  have he := hd₁.comp (soundSpaceReflect z) soundSpaceReflect.hasFDerivAt
  constructor
  · rw [timePartial,timePartial,he.fderiv,comp_apply,soundSpaceReflect_apply,neg_zero]
  · apply ext_inner_right ℝ
    intro e
    rw [inner_neg_left,spatialGradient_inner he.differentiableAt,spatialGradient_inner hd,
      he.fderiv,comp_apply,soundSpaceReflect_apply]
    rw [show ((0:ℝ),-e) = -((0:ℝ),e) by simp,map_neg]

set_option maxHeartbeats 8500000 in
theorem WeakBalanceOn.originReflection {I : Set ℝ} {u b : SpaceTime → ℝ} {A : SpaceTime → Space}
    (h : WeakBalanceOn I u A b) :
    WeakBalanceOn I (u ∘ soundSpaceReflect) (fun z => -A (soundSpaceReflect z)) (b ∘ soundSpaceReflect) := by
  intro φ hφ hCompact hSupport
  let ψ := φ ∘ soundSpaceReflect
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp soundSpaceReflect.contDiff
  have hK : HasCompactSupport ψ := by
    change HasCompactSupport (φ ∘ (spaceTimeOriginHomeomorph : SpaceTime → SpaceTime))
    exact hCompact.comp_homeomorph spaceTimeOriginHomeomorph
  have hS : tsupport ψ ⊆ soundSpaceReflect ⁻¹' tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport φ).preimage soundSpaceReflect.continuous)
    intro z hz
    exact subset_closure hz
  have hT : tsupport ψ ⊆ Prod.fst ⁻¹' I := by
    intro z hz
    have hr : soundSpaceReflect z ∈ tsupport φ := hS hz
    exact hSupport (a := soundSpaceReflect z) hr
  have hVol : MeasurePreserving soundSpaceReflect (volume : Measure SpaceTime) volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure Space))
  have hEmbedding : MeasurableEmbedding soundSpaceReflect := by
    change MeasurableEmbedding (spaceTimeOriginHomeomorph : SpaceTime → SpaceTime)
    exact spaceTimeOriginHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hEq :
      balanceTest (u ∘ soundSpaceReflect) (fun z => -A (soundSpaceReflect z)) (b ∘ soundSpaceReflect) φ =
        balanceTest u A b ψ ∘ soundSpaceReflect := by
    funext z
    obtain ⟨ht,hx⟩ := reflected_test_derivatives φ hφ z
    simp only [balanceTest,Function.comp_apply,ψ,ht,hx,soundSpaceReflect_twice,
      inner_neg_left,inner_neg_right]
  rw [hEq]
  obtain ⟨hInt,hZero⟩ := h ψ hψ hK hT
  exact ⟨hVol.integrable_comp_of_integrable hInt,
    (hVol.integral_comp hEmbedding (balanceTest u A b ψ)).trans hZero⟩

end ChaplyginBlowup.Acoustic
