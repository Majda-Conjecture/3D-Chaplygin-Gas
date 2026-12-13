import ChaplyginBlowup.LongitudinalConstructedProfileMixedGrade
import ChaplyginBlowup.SoundProfileAcousticSymbolFromFlow

/-! The longitudinal estimates apply to the normalized primitive already
used by the closed profile step. The two budgets from the projected
remainder may differ, and the original period and radial weight are retained. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxHeartbeats 7500000 in
theorem actualLongitudinalProfile_closed_word_of_remainder
    {T p : ℝ} (hT : 0 < T) (hp : 0 < p) {K : Set Space} (hK : IsCompact K)
    {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ) {m₀ : Space} (hm₀ : m₀ ≠ 0)
    {H d a r A s C M amp B₂ B₀ : ℝ} {N : ℕ} (hH : 0 ≤ H) (hd : 0 < d)
    (hFlow : ClosedSlabFlowRegularity T X v) (B : ℕ → ℝ) (hB : B 0 ≤ H)
    (hDX : ProfileTotalJetBound T (velocityJacobian X) N 0 a r B)
    (hA : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 ≤ s) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hamp : 0 < amp) (h₂ : 0 ≤ B₂)
    (R' : SoundProfile) (t : Icc (0:ℝ) T) (l : List SpaceTime) (j : ℕ)
    (w : Space → ℝ) (hw : Continuous w) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 p))
    let P (e : SpaceTime × ℝ) := longitudinalProfile p (c e.1) (b e.1) (fun θ => R' (e.1,θ)) e.2
    let δ := d*(‖m₀‖/(1+H))^2
    let V := 3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*M*M
    let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*C*V
    let r' := (1+3*δ⁻¹*Q)*r
    let D := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*M
    let price := (3*max 1 (2*p)*D*(max B₂ B₀))*weight (l.length+(j-1)) A (max r' s)
    ContinuousOn X S → ContinuousOn Y S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ c S →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    ContDiffOn ℝ ∞ R' Ω → (∀ z ∈ Ω, Y z.1 ∉ K → R' z = 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R' (z,θ)) p ∧ averageOf p (fun θ => R' (z,θ)) = 0) →
    (∀ x, Y (t,x) ∈ K → ∀ u : List SpaceTime, u.Sublist l →
      ‖orderedDerivativeWithin S u c (t,x)‖ ≤ C*weight u.length A r ∧
      ‖orderedDerivativeWithin S u b (t,x)‖ ≤ M*weight u.length A r) →
    (∀ u : List SpaceTime, u.Sublist l → let F := closedProfileAngleWord t u (j-1) R'
      (∀ y, ‖F y‖ ≤ amp*(B₀*weight (u.length+(j-1)) A s)) ∧
      eLpNorm (fun y : Space × ℝ => w y.1 • F y) 2 ν ≤ ENNReal.ofReal (amp*(B₂*weight (u.length+(j-1)) A s))) →
    let out := closedProfileAngleWord t l j P
    (∀ y, ‖out y‖/amp ≤ price) ∧
    eLpNorm (fun y : Space × ℝ => w y.1 • out y) 2 ν ≤ ENNReal.ofReal (amp*price) := by
  intro I S Ω ν P δ V Q r' D price hX hY hb hc hInv hPhase hSpeed hR hOff hAngular hCoeff hInput out
  obtain ⟨hδ,hSize⟩ := closedProfile_acousticSymbol_lower_of_flow hm₀ hH hd hFlow B hB hDX hPhase hSpeed
  have hNonneg : 0 ≤ max B₂ B₀ := h₂.trans (le_max_left _ _)
  have hMono (B' : ℝ) (h' : B' ≤ max B₂ B₀) (k : ℕ) :
      amp*(B'*weight k A s) ≤ amp*(max B₂ B₀*weight k A s) := by
    have hW : 0 ≤ weight k A s := by unfold weight; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' hW) hamp.le
  have h := constructed_longitudinal_mixed_grade hT hp hK X Y b c R' t l j w hw hamp hA hr hs hC hM hδ hNonneg
    hX hY hb hc (fun z hz x => hInv ⟨z,hz⟩ x)
    (fun z hz y hy => hSize ⟨z,hz⟩ y hy) hR hOff hAngular hCoeff
    (fun u hu => ⟨fun y => ((hInput u hu).1 y).trans (hMono _ (le_max_right _ _) _),
      (hInput u hu).2.trans (ENNReal.ofReal_le_ofReal (hMono _ (le_max_left _ _) _))⟩)
  have hP : P = fun e => -phaseAcousticInverse (c e.1) (b e.1)
      (normalizedPrimitive p (fun θ => R' (e.1,θ)) e.2) :=
    funext fun e => longitudinalProfile_eq p (c e.1) (b e.1) (fun θ => R' (e.1,θ)) e.2
  dsimp only [out]
  rw [hP]
  exact h

end ChaplyginBlowup.Acoustic
