import ChaplyginBlowup.SeedPhysicalProfileGrades
import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates
import ChaplyginBlowup.SoundProfileClosedRecursionStep
import ChaplyginBlowup.PeriodicBump

/-! The induction state retains the actual step of the finite family.
The following incoming profile belongs to that step; earlier profiles
are the completed ones of the same family. -/
noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic Angle

def PhysicalSeedStepBounds (T X μ : ℝ) (b q n : ℕ) (W : SpaceTime → SoundState)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) : Prop :=
  ∃ (old : ℕ → SoundProfile) (L : SpaceTime → SoundState) (κ : SpaceTime × ℝ → Space)
      (U : SoundProfile) (J J' : Set Space),
    ClosedProfileStepEquations T period n W L m old κ U J J' ∧
    (∀ x θ, κ ((0,x),θ) = 0) ∧ (∀ j, 1 ≤ j → j < n → old j = V j) ∧
    V n = (fun e => old n e+L e.1+(κ e,0)) ∧
    (∀ j, 1 ≤ j → j ≤ n → CompletedProfileMixedGrades T X μ b q (V j)) ∧
    IncomingProfileMixedGrades T X μ b q U

theorem CompletedProfileMixedGrades.mono {T X μ : ℝ} {b b' q p : ℕ} {U : SoundProfile}
    (h : CompletedProfileMixedGrades T X μ b q U) (hx : 1 ≤ X) (hm : 0 ≤ μ)
    (hb : b' ≤ b) (hp : q ≤ p) : CompletedProfileMixedGrades T X μ b' p U := by
  intro t i hi j l size field
  obtain ⟨v,pt,sc⟩ := h t i (hi.trans hb) j l
  exact ⟨v.mono (mixed_rate_enlarge_exponent hx (pow_nonneg hm _) hp l.length j),
    fun y => (pt y).trans (mixed_rate_enlarge_exponent hx (sq_nonneg μ) hp l.length j),
    sc.mono (mixed_rate_enlarge_exponent hx (pow_nonneg hm _) hp l.length j)⟩

theorem IncomingProfileMixedGrades.mono {T X μ : ℝ} {b b' q p : ℕ} {U : SoundProfile}
    (h : IncomingProfileMixedGrades T X μ b q U) (hx : 1 ≤ X) (hm : 0 ≤ μ)
    (hb : b' ≤ b) (hp : q ≤ p) : IncomingProfileMixedGrades T X μ b' p U := by
  intro t i hi j l size
  obtain ⟨v,c⟩ := h t i (hi.trans hb) j l
  exact ⟨v.mono (mixed_rate_enlarge_exponent hx (pow_nonneg hm _) hp l.length j),
    c.mono (mixed_rate_enlarge_exponent hx (sq_nonneg μ) hp l.length j)⟩

end ChaplyginBlowup.Seed
