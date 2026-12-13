import ChaplyginBlowup.SoundLongitudinalProfile
import ChaplyginBlowup.ProjectedSoundProfiles

/-! Read the actual scalar coefficients of the incoming acoustic wave
as used in the spatial transverse source. -/

noncomputable section

open Set InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

theorem longitudinalProfile_closedCoefficients {T p : ℝ}
    (b : SpaceTime → Space) (c : SpaceTime → ℝ) (R : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R (z.1,β)) z.2
    let ell (z : SpaceTime × ℝ) := ⟪b z.1,(P z).fst⟫/‖b z.1‖^2
    let σ (z : SpaceTime × ℝ) := (P z).snd
    ContDiffOn ℝ ∞ b S → (∀ z ∈ S, b z ≠ 0) → ContDiffOn ℝ ∞ P Ω →
    ContDiffOn ℝ ∞ ell Ω ∧ ContDiffOn ℝ ∞ σ Ω ∧ P = fun z => (ell z • b z.1,σ z) := by
  intro S Ω P ell σ hb hNz hP
  have hLift : ContDiffOn ℝ ∞ (fun z : SpaceTime × ℝ => b z.1) Ω :=
    hb.comp contDiff_fst.contDiffOn (fun _ h => h.1)
  have hDen : ContDiffOn ℝ ∞ (fun z : SpaceTime × ℝ => ‖b z.1‖^2) Ω :=
    (contDiff_norm_sq ℝ).comp_contDiffOn hLift
  refine ⟨(hLift.inner ℝ hP.fst).div hDen (fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hNz z.1 hz.1))),
    hP.snd,?_⟩
  funext z
  apply Prod.ext
  · have hParallel : ∃ α : ℝ, (P z).fst = α • b z.1 := by
      dsimp only [P]
      rw [longitudinalProfile_eq]
      refine ⟨((normalizedPrimitive p (fun β => R (z.1,β)) z.2).snd)/(c z.1*‖b z.1‖^2),?_⟩
      simp only [phaseAcousticInverse,Prod.fst_neg,neg_smul,neg_div,neg_neg]
    obtain ⟨α,hα⟩ := hParallel
    change (P z).fst = (⟪b z.1,(P z).fst⟫/‖b z.1‖^2) • b z.1
    by_cases hz : b z.1 = 0
    · rw [hα,hz]
      simp
    · rw [hα,real_inner_smul_right,real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]
  · rfl

end ChaplyginBlowup.Acoustic
