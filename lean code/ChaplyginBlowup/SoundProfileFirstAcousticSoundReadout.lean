import ChaplyginBlowup.SoundProfileFirstAcousticDrive

/-! The literal sound component of the first longitudinal profile on
the whole closed physical window. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

theorem closedFirstLongitudinalProfile_snd_eq {T p : ℝ}
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (b a : SpaceTime → Space) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    let P (w : SpaceTime × ℝ) := longitudinalProfile p (c w.1) (b w.1) (fun β => R (w.1,β)) w.2
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ∀ w ∈ S ×ˢ (univ : Set ℝ), b w.1 ≠ 0 →
      (P w).snd = (2*⟪b w.1,velocityJacobian v w.1 (a w.1)⟫/(c w.1*‖b w.1‖^2))*
        normalizedPrimitive p f w.2 := by
  intro S Z κ R P hv hc ha w hw hNormal
  let z := w.1
  let D := closedFirstAcousticDrive v c b a z
  let F := normalizedPrimitive p f w.2
  have hD : ⟪b z,D.fst⟫ = 2*⟪b z,velocityJacobian v z (a z)⟫ := by
    change ⟪b z,(2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (a z))⟫ = _
    rw [phaseLongitudinal_apply,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hNormal))]
  have hP := closedFirstLongitudinalProfile_eq_angularPrimitive (T := T) (p := p) v c b a f hf hv hc ha
    z hw.1 w.2
  change P w = _ at hP
  rw [hP]
  change (-F)*(-⟪b z,D.fst⟫/(c z*‖b z‖^2)) = _
  rw [hD,neg_div,neg_mul_neg,mul_comm]

end ChaplyginBlowup.Acoustic
