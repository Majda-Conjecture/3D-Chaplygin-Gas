import ChaplyginBlowup.SoundLongitudinalProfile
import ChaplyginBlowup.ProfileAngularSmooth

/-! The actual acoustic profile inverse preserves joint smoothness
in the slow parameters and the angle. -/

noncomputable section

open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem phaseAcousticInverse_contDiff {n : ℕ∞ω}
    {c : X → ℝ} {m : X → Space} {F : X → SoundState}
    (hc : ContDiff ℝ n c) (hm : ContDiff ℝ n m) (hF : ContDiff ℝ n F)
    (hc₀ : ∀ x, c x ≠ 0) (hm₀ : ∀ x, m x ≠ 0) :
    ContDiff ℝ n (fun x => phaseAcousticInverse (c x) (m x) (F x)) := by
  have hD : ContDiff ℝ n (fun x => c x*‖m x‖^2) :=
    hc.mul ((contDiff_norm_sq ℝ).comp hm)
  have h₀ : ∀ x, c x*‖m x‖^2 ≠ 0 := fun x =>
    mul_ne_zero (hc₀ x) (pow_ne_zero _ (norm_ne_zero_iff.mpr (hm₀ x)))
  exact ((hF.snd.neg.div hD h₀).smul hm).prodMk
    ((hm.inner ℝ hF.fst).neg.div hD h₀)

theorem longitudinalProfile_joint_contDiff [ProperSpace X] {P : ℝ} (hP : 0 ≤ P)
    {c : X → ℝ} {m : X → Space} {F : X × ℝ → SoundState}
    (hc : ContDiff ℝ ∞ c) (hm : ContDiff ℝ ∞ m) (hF : ContDiff ℝ ∞ F)
    (hc₀ : ∀ x, c x ≠ 0) (hm₀ : ∀ x, m x ≠ 0) :
    ContDiff ℝ ∞ (fun z : X × ℝ => -phaseAcousticInverse (c z.1) (m z.1)
      (Angle.normalizedPrimitive P (fun θ => F (z.1,θ)) z.2)) :=
  (phaseAcousticInverse_contDiff (hc.comp contDiff_fst) (hm.comp contDiff_fst)
    (Angle.normalizedPrimitive_joint_contDiff hP hF)
    (fun z => hc₀ z.1) (fun z => hm₀ z.1)).neg

end ChaplyginBlowup.Acoustic
