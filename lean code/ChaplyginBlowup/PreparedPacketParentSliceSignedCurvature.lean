import ChaplyginBlowup.PreparedPacketCurvatureCoefficientCost
import ChaplyginBlowup.PreparedPacketSpatialHessianSplit

/-! Feed the measured finite-packet Hessian into the signed trial condition
with its common-cost remainder. The parent and leading signed bounds retain
their own geometric budgets. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 16500000 in
theorem ClosedSoundProfilePrefix.phaseGraph_signedCurvature_of_parentSpatialHessian_of_commonCost
    {T w R U UA Ξ Ldata freq Peak D B B₁ B₂ F F₁ C₀ C₁ C₂ Kparent Klead : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 2 ≤ N) (hfq : 1 ≤ freq)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp
      (fun z => (f z.2 • a z.1,0)))
    (hU : 1 ≤ U) (hAU : UA ≤ U) (hCommon : P.CommonCostBound U UA) (hCost : U ≤ Ldata*Ξ)
    (hPeak : 0 ≤ Peak) (hPeakU : Peak ≤ Real.exp U)
    (hD : 0 ≤ D ∧ D ≤ Real.exp U) (hB : 0 ≤ B ∧ B ≤ Real.exp U)
    (hB₁ : 0 ≤ B₁ ∧ B₁ ≤ Real.exp U) (hB₂ : 0 ≤ B₂ ∧ B₂ ≤ Real.exp U)
    (hF : 0 ≤ F ∧ F ≤ Real.exp U) (hF₁ : 0 ≤ F₁ ∧ F₁ ≤ Real.exp U)
    (hC₀ : 0 ≤ C₀ ∧ C₀ ≤ Real.exp U) (hC₁ : 0 ≤ C₁ ∧ C₁ ≤ Real.exp U)
    (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ Real.exp U) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let old (z : SpaceTime) : SoundState := (v z,c z)
    let W (z : SpaceTime) : SoundState := old z+∑ i ∈ Icc 1 N,
      (freq⁻¹)^i • (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    let b (z : SpaceTime) := 2*⟪normal z,velocityJacobian v z (a z)⟫/(c z*‖normal z‖^2)
    let H (s : SpaceTime → ℝ) := velocityJacobian (spatialGradient (chaplyginEnthalpy (fun z => (s z)⁻¹)))
    let lead (z : SpaceTime) := leadingPacketEnthalpyHessian (normal z) 1
      (⟪normal z,velocityJacobian v z (a z)⟫*deriv f (freq*φ z))
    let L := ‖(snd ℝ Space ℝ).comp soundFibreEquiv.symm.toContinuousLinearMap‖
    let κ := 20+(2:ℝ)^16+16*L*(1+8*N)+4*Real.pi+N
    let remainder := Real.exp ((17*κ)*U)
    (∀ t : I, 0 < amp t ∧ amp t ≤ Peak) →
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ContDiffOn ℝ ∞ normal S → ContDiffOn ℝ ∞ φ S → ContDiff ℝ ∞ f →
    (∀ z ∈ S, c z ≠ 0 ∧ normal z ≠ 0) →
    (∀ (t : I) x, normal (t,x) = gradient (fun y => φ (t,y)) x) →
    (∀ z ∈ S, ∀ β, (P.oscillation 2 (z,β)).snd = b z*normalizedPrimitive (2*Real.pi) f β) →
    Function.Periodic f (2*Real.pi) → averageOf (2*Real.pi) f = 0 →
    (∀ β, |f β| ≤ F) → (∀ β, |deriv f β| ≤ F₁) →
    (∀ (t : I) x, |b (t,x)| ≤ B ∧ ‖gradient (fun y => b (t,y)) x‖ ≤ B₁ ∧
      ‖fderiv ℝ (gradient (fun y => b (t,y))) x‖ ≤ B₂) →
    (∀ (t : I) x i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ (t,y))) x‖ ≤ D^i) →
    (∀ (t : I) x, |c (t,x)| ≤ C₀ ∧ ‖gradient (fun y => c (t,y)) x‖ ≤ C₁ ∧
      ‖fderiv ℝ (gradient (fun y => c (t,y))) x‖ ≤ C₂) →
    (∀ (t : I) (x q : Space),
      ⟪fderiv ℝ (gradient (fun y : Space => (1-(c (t,y))^2)/2)) x q,q⟫ ≤ Kparent*‖q‖^2) →
    (∀ (t : I) (x q : Space), ⟪lead (t,x) q,q⟫ ≤ Klead*‖q‖^2) →
    0 ≤ remainder ∧ remainder ≤ Real.exp (((17*κ)*Ldata)*Ξ) ∧
    ∀ cNew : SpaceTime → ℝ, ContDiff ℝ 2 cNew → EqOn cNew (Prod.snd ∘ W) S →
      ∀ (t : I) (x q : Space), ⟪H cNew (t,x) q,q⟫ ≤
        (Kparent+Klead+remainder*(freq⁻¹+(freq^2)⁻¹))*‖q‖^2 := by
  intro I S old W b H lead L κ remainder hAmp hW hv hc ha hn hφ hf hNonzero hNormal hSound hPeriod hMean
    hOsc hOsc' hb hφJet hcJet hParent hLead
  have hκ : 0 ≤ κ := by
    have hL : 0 ≤ L := norm_nonneg _
    have hPi := Real.pi_pos.le
    dsimp only [κ]
    positivity
  have hPrice : remainder ≤ Real.exp (((17*κ)*Ldata)*Ξ) := by
    apply Real.exp_le_exp.mpr
    rw [mul_assoc (17*κ) Ldata]
    exact mul_le_mul_of_nonneg_left hCost (by positivity)
  have hCap := P.signedEnthalpyRemainderCost_le_exp hN hU hAU hCommon hPeak hPeakU
    hD hB hB₁ hB₂ hF hF₁ hC₀ hC₁ hC₂
  have hFreq₀ : 0 ≤ freq := zero_le_one.trans hfq
  refine ⟨Real.exp_nonneg _,hPrice,?_⟩
  intro cNew hNew hAgree
  refine @preparedPacket_physicalEnthalpyHessian_le_of_parentSpatialHessian
    T freq Kparent Klead remainder cNew old W lead
    (fun y _ => hNew.differentiable (by norm_num) y) hAgree hParent hLead ?_
  intro τ y
  obtain ⟨E,hE,hBound⟩ := P.phaseGraph_enthalpyHessian_of_completedWords hT hN hfq hPeak hD.1 hAmp
    τ y 1 (a (τ,y)) (by simp) hW hv hc ha hn hφ hf hNonzero (hNormal τ y) hSound
    hPeriod hMean hOsc hOsc' (hb τ y).1 (hb τ y).2.1 (hb τ y).2.2
    (hφJet τ y) (hcJet τ y).1 (hcJet τ y).2.1 (hcJet τ y).2.2
  change ‖fderiv ℝ (gradient (fun y : Space => (1-((W (τ,y)).snd)^2)/2)) y-
    fderiv ℝ (gradient (fun y : Space => (1-(c (τ,y))^2)/2)) y-lead (τ,y)‖ ≤
      remainder*(freq⁻¹+(freq^2)⁻¹)
  change fderiv ℝ (gradient (fun y : Space => (1-((W (τ,y)).snd)^2)/2)) y-
    fderiv ℝ (gradient (fun y : Space => (1-(c (τ,y))^2)/2)) y = lead (τ,y)+E at hE
  rw [hE,add_sub_cancel_left]
  exact hBound.trans (mul_le_mul_of_nonneg_right hCap.2 (by positivity))

end ChaplyginBlowup.Acoustic
