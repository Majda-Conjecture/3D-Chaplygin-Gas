import ChaplyginBlowup.SoundProfileFirstAcousticDrive

/-! Identify the angular primitive of the supported closed source with
the two components of the manuscript's literal second profile. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 11500000 in
theorem closedFirstLongitudinalProfile_eq_manuscript_components {T p : ℝ}
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (b a : SpaceTime → Space) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    let P (w : SpaceTime × ℝ) := longitudinalProfile p (c w.1) (b w.1) (fun β => R (w.1,β)) w.2
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    ∀ w ∈ O ×ˢ (univ : Set ℝ), c w.1 ≠ 0 → b w.1 ≠ 0 →
      (P w).fst = (normalizedPrimitive p f w.2 *
        (fderiv ℝ c w.1 (0,a w.1)/c w.1-spatialDivergence a w.1)/‖b w.1‖^2) • b w.1 ∧
      (P w).snd = (2*⟪b w.1,velocityJacobian v w.1 (a w.1)⟫/(c w.1*‖b w.1‖^2))*
        normalizedPrimitive p f w.2 := by
  intro S O Z κ R P hv hc ha w hw hcz hbz
  let z := w.1
  change c z ≠ 0 at hcz
  change b z ≠ 0 at hbz
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hNear : S ∈ 𝓝 z := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.1) hOS
  have hSlice : fderiv ℝ (fun x => c (z.1,x)) z.2 (a z) = fderiv ℝ c z (0,a z) := by
    have hcd := ((hc.contDiffAt hNear).differentiableAt (by simp)).hasFDerivAt
    have hd := hcd.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (a z)) hd.fderiv
  have hP := closedFirstLongitudinalProfile_eq_angularPrimitive (T := T) (p := p) v c b a f hf hv hc ha
    z (hOS hw.1) w.2
  change P w = _ at hP
  rw [hP]
  have hNorm₀ := norm_ne_zero_iff.mpr hbz
  have hNorm : ‖b z‖^2 ≠ 0 := pow_ne_zero 2 hNorm₀
  let D := closedFirstAcousticDrive v c b a z
  let ρ := normalizedPrimitive p f w.2
  have hD₀ : D.snd = fderiv ℝ c z (0,a z)-c z*spatialDivergence a z := by
    change fderiv ℝ (fun x => c (z.1,x)) z.2 (a z)-c z*spatialDivergence a z = _
    rw [hSlice]
  have hD₁ : ⟪b z,D.fst⟫ = 2*⟪b z,velocityJacobian v z (a z)⟫ := by
    change ⟪b z,(2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (a z))⟫ = _
    rw [phaseLongitudinal_apply,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hNorm]
  constructor
  · change (-ρ) • ((-D.snd/(c z*‖b z‖^2)) • b z) =
      (ρ*(fderiv ℝ c z (0,a z)/c z-spatialDivergence a z)/‖b z‖^2) • b z
    rw [smul_smul,hD₀]
    congr 1
    field_simp [hcz,hNorm₀] <;> ring
  · change (-ρ)*(-⟪b z,D.fst⟫/(c z*‖b z‖^2)) =
      (2*⟪b z,velocityJacobian v z (a z)⟫/(c z*‖b z‖^2))*ρ
    rw [hD₁,neg_div,neg_mul_neg,mul_comm]

end ChaplyginBlowup.Acoustic
