import ChaplyginBlowup.LeadingProfileFrameWordCost
import ChaplyginBlowup.TransverseHistoryNormalizedTraceData

/-! Evaluate the finite-order Gram estimates on the actual frame and
generator that already carry the leading ray. Neither field is changed. -/

noncomputable section

open Set ContinuousLinearMap MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev Variational DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 23000000 in
theorem exists_leadingCutoff_frameWeights_of_actualFlow :
    ∃ Ce : ℝ, 0 < Ce ∧
    ∀ {T a r H L θ : ℝ} (hT : 0 < T) {O : Set Space} (hO : IsOpen O)
      (X Y v : SpaceTime → Space) (R : E →ₗᵢ[ℝ] Space)
      (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (A : Space → Trace T (E →L[ℝ] E)),
      0 ≤ a → 1 ≤ r → 0 ≤ H → 0 ≤ L → 0 < θ → θ ≤ 1 →
      let I := Icc (0 : ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let K (k : ℕ) := H * profileTimeFactor L k
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) x, HasDerivWithinAt (fun u => X (u, x)) (v (t, X (t, x))) I (t : ℝ)) →
      (∀ (t : I) x, Y (t, X (t, x)) = x) → (∀ (t : I) x, X (t, Y (t, x)) = x) →
      ProfileTotalJetBound T (velocityJacobian X) 0 0 a r K →
      ProfileTotalJetBound T (velocityJacobian Y ∘ flowLift X) 0 0 a r K →
      ProfileTotalJetBound T (v ∘ flowLift X) 0 0 a r K →
      ContDiffOn ℝ ∞ Q O → ContDiffOn ℝ ∞ Q₁ O →
      (∀ y ∈ O, ∀ t : I, Q y t = (velocityJacobian X (t, y)).comp R.toContinuousLinearMap) →
      (∀ y ∈ O, ∀ t : I, Q₁ y t = (velocityJacobian v (flowLift X (t, y))).comp (Q y t)) →
      (∀ y ∈ O, ∀ t : I, A y t =
        -(2 : ℝ) • ((Ring.inverse (gramOperator (Q y t))).comp (Q y t).adjoint).comp (Q₁ y t)) →
      let Hq := ‖R.toContinuousLinearMap‖ * H
      let Kf := 1 + H
      let rΓ := 2 * max r (2 * r * (1 + 3 * Kf^2 * Hq^2))
      let aΓ := a + θ * (1 + a)
      let cost := closedProfileFrameWordCosts Ce a r H L θ ‖R.toContinuousLinearMap‖ 0
      let Amax := 2 * Kf * Hq * weight 1 a r
      (∀ y ∈ O, ‖Q y‖ ≤ Hq ∧ ‖A y‖ ≤ Amax) ∧
      (∀ y ∈ O, ∀ t : I, ∀ z, ‖z‖ ≤ Kf * ‖Q y t z‖) ∧
      0 ≤ cost.frame ∧ 0 ≤ cost.generator ∧
      ∀ (t : I) (x : Space × ℝ), x.1 ∈ O → ∀ m,
        ‖orderedWordJet transverseLabelAngleAxis (fun z : Space × ℝ => Q z.1 t) x m‖ ≤
          cost.frame * weight m aΓ rΓ ∧
        ‖orderedWordJet transverseLabelAngleAxis (fun z : Space × ℝ => A z.1 t) x m‖ ≤
          cost.generator * weight m aΓ rΓ := by
  obtain ⟨Ce, hCe, hGram⟩ := exists_closedGram_uniformLabelAngle_of_actualFlow (E := E)
  refine ⟨Ce, hCe, ?_⟩
  intro T a r H L θ hT O hO X Y v R Q Q₁ A ha hr hH hL hθ hθ₁
    I S K hX hY hv hPath hYX hXY hFJet hYJet hVJet hQ hQ₁ hQvalue hQ₁value hAval
    Hq Kf rΓ aΓ cost Amax
  obtain ⟨_, _, _, hCaps, hFiber, hQCost, _, _, hACost, _, hJets⟩ :=
    hGram hT hO X Y v R 0 Q Q₁ ha hr hH hL hθ hθ₁ hX hY hv hPath hYX hXY hFJet hYJet hVJet
      hQvalue hQ₁value
  obtain ⟨B, _, _, _, hB⟩ := exists_transverseHistory_normalizedTraceData
    (show 0 < Kf by dsimp only [Kf]; positivity) Q Q₁ (fun _ => 0) hQ hQ₁ contDiffOn_const hFiber
  refine ⟨?_, hFiber, hQCost, hACost, ?_⟩
  · intro y hy
    have he : A y = B y := ContinuousMap.ext fun t => (hAval y hy t).trans ((hB y hy).2.2 t).1.symm
    refine ⟨(hCaps y hy).1, ?_⟩
    rw [he]
    exact ((hB y hy).1.trans (mul_le_mul_of_nonneg_left (hCaps y hy).2
      (by dsimp only [Kf]; positivity))).trans_eq (by dsimp only [Amax]; ring)
  · intro t x hx m
    let W (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
    let W₁ (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q₁ z.2.1) z.1
    let M (z : ℝ × (Space × ℝ)) :=
      -(2 : ℝ) • ((Ring.inverse (gramOperator (W z))).comp (W z).adjoint).comp (W₁ z)
    have hQEq : profileSlabTimeSlice T W 0 t = fun z : Space × ℝ => Q z.1 t := by
      funext z
      simp only [profileSlabTimeSlice, iteratedDerivWithin_zero, W, traceExtension, projIcc_of_mem hT.le t.property]
      exact congrArg (Q z.1) (Subtype.ext rfl)
    have hAEq : EqOn (profileSlabTimeSlice T M 0 t) (fun z : Space × ℝ => A z.1 t)
        (O ×ˢ (univ : Set ℝ)) := by
      intro z hz
      simpa only [profileSlabTimeSlice, iteratedDerivWithin_zero, M, W, W₁, traceExtension,
        projIcc_of_mem hT.le t.property] using (hAval z.1 hz.1 t).symm
    have hEq : orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T M 0 t) x m =
        orderedWordJet transverseLabelAngleAxis (fun z : Space × ℝ => A z.1 t) x m := by
      apply PiLp.ext
      intro w
      exact orderedDerivative_congr (hO.prod isOpen_univ) _ hAEq ⟨hx, mem_univ _⟩
    have h := hJets t 0 le_rfl x hx m
    have hQ' : ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T W 0 t) x m‖ ≤
        cost.frame * weight m aΓ rΓ := h.1
    have hA' : ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T M 0 t) x m‖ ≤
        cost.generator * weight m aΓ rΓ := h.2.2.2.1
    exact ⟨hQEq ▸ hQ', hEq ▸ hA'⟩

end ChaplyginBlowup.Ray
