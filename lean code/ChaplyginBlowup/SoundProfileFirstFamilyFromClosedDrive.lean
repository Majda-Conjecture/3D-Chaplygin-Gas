import ChaplyginBlowup.SoundFirstProfileFamily
import ChaplyginBlowup.SoundProfileFirstAcousticFormula

/-! The same second profile used in the closed weighted estimate
also cancels the first two Laurent coefficients. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 12000000 in
theorem firstProfileCoefficients_zero_of_closedDrive {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {N : ℕ} (hN : 1 < N) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ)
    (b a : SpaceTime → Space) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfPer : Function.Periodic f p) (hf₀ : averageOf p f = 0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω₀ := O ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let K (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let R (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    let P (w : SpaceTime × ℝ) := longitudinalProfile p (c w.1) (b w.1) (fun β => R (w.1,β)) w.2
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ b S →
    ContDiffOn ℝ ∞ a S →
    EqOn b (spatialGradient φ) O → (∀ z ∈ S, c z ≠ 0 ∧ b z ≠ 0) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ ⟪b z,a z⟫ = 0) →
    (∀ z ∈ O, materialDerivative v a z = Ray.amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    ∃ V : ℕ → SoundProfile, V 1 = K ∧ V 2 = P ∧
      (∀ w ∈ Ω₀, profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) ∧
      EqOn (soundProfileCoefficient N 0 Z φ V) 0 Ω₀ ∧
      EqOn (soundProfileCoefficient N 1 Z φ V) 0 Ω₀ := by
  intro I S O Ω₀ Z κ K R P hv hc hφ hb ha hGrad hNz hGeom hRate
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  obtain ⟨W,hW₁,_,_,_,hθ,hVel,hSound,hZero,hOne⟩ :=
    exists_firstSoundProfileFamily_on_closedSlab (Z := Z) (φ := φ) (m := b) (a := a)
      hT hp hN hf hfPer hf₀ (hv.prodMk hc) hφ hb ha hGrad hNz hGeom hRate
  let V := Function.update W 2 P
  have hSame (j : ℕ) (hj : j ≤ 1) : V j = W j := Function.update_of_ne (by omega) _ _
  have hV₁ : V 1 = K := (hSame 1 le_rfl).trans hW₁
  have hV₂ : V 2 = P := Function.update_self _ _ _
  have hEq₂ : EqOn (V 2) (W 2) Ω₀ := by
    intro w hw
    have h := hNz w.1 (hOS hw.1)
    obtain ⟨h1,h2⟩ := closedFirstLongitudinalProfile_eq_manuscript_components (T := T) (p := p) v c b a f hf
      hv hc ha w hw h.1 h.2
    rw [hV₂]
    exact Prod.ext (h1.trans (hVel w hw).symm) (h2.trans (hSound w hw).symm)
  refine ⟨V,hV₁,hV₂,by rw [hSame 1 le_rfl]; exact hθ,?_,?_⟩
  · intro w hw
    have he := soundProfileCoefficient_congr_prefix (N := N) (k := 0) (Z := Z) (φ := φ)
      (V := V) (W := W) hSame
    rw [he]
    exact hZero hw
  · intro w hw
    have hNear : V 2 =ᶠ[𝓝 w] W 2 :=
      Filter.mem_of_superset ((hO.prod isOpen_univ).mem_nhds hw) hEq₂
    have hD := hNear.fderiv_eq (𝕜 := ℝ)
    have hφd := ((hφ.mono hOS).contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have he := soundProfileCoefficient_congr_fastSymbol (Z := Z) (w := w) (show 1 ≤ (1:ℕ) by decide) hN hφd
      (hGeom w.1 hw.1).1 (V := V) (W := W)
      hSame
      (by simp only [profileAngleDerivative,hD])
    exact he.trans (hOne hw)

end ChaplyginBlowup.Acoustic
