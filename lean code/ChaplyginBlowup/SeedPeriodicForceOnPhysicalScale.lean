import ChaplyginBlowup.SeedKnownForceFromCompletedProfiles
import ChaplyginBlowup.SeedPeriodicForceScale

/-! A single scale exponent controls the original, unaveraged force of
every fixed step. The coefficient bounds and all completed lower profiles
are those at the same time and on the same physical slab. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem known_force_quadratic_on_physical_scale (b q n : ℕ) {M Rm : ℝ} (hM : 0 ≤ M) (hm : 0 ≤ Rm) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {T μ : ℝ}, 0 < T → 0 ≤ μ → μ ≤ 1 →
    ∀ (V : ℕ → SoundProfile) (m : SpaceTime → Space),
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := X^p
    ContDiffOn ℝ ∞ m S → (∀ k ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (V k) Ω) →
    (∀ k ∈ Finset.Icc 1 (n-1), CompletedProfileMixedGrades T X μ b q (V k)) →
    (∀ (t : I) k, k ≤ b → SpatialGevreySup
      (fun x => orderedDerivativeWithin S (List.replicate k ((1,0):SpaceTime)) m (t,x)) M Rm) →
    ∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2
      (profileTimeAngleSlice T (profileKnownForceWithin S n m V) t i j θ)
      ((D*(D^j*(j.factorial:ℝ)^2))*μ^2) D := by
  obtain ⟨p,budget⟩ := periodicKnownForceCost_scale b n q M Rm
  refine ⟨p,?_⟩
  intro X hX T μ hT hμ hu V m I S Ω D sm reg grades normal t i hi j θ
  let Z := X^q
  let A := 4*(4*Z)
  let cost := periodicKnownForceCost n i Z M
  have hx := zero_le_one.trans (one_le_two.trans hX)
  have z₀ : 0 ≤ Z := pow_nonneg hx _
  have a₀ : 0 ≤ A := by dsimp only [A]; positivity
  have c₀ : 0 ≤ cost := periodicKnownForceCost_nonneg z₀ hM n i
  have d₀ : 0 ≤ D := pow_nonneg hx _
  obtain ⟨pay,angle,radius⟩ := budget X hX i hi
  have bound : SpatialGevreyL2 (profileTimeAngleSlice T (profileKnownForceWithin S n m V) t i j θ)
      ((cost*(A^j*(j.factorial:ℝ)^2))*μ^2) (2*(2*max A Rm)) :=
    known_force_from_completed_mixed_profiles hT hx hμ hu hM hm b q n V m t i hi j θ sm reg grades
      (fun k hk => normal t k (hk.trans hi))
  have mono : cost*(A^j*(j.factorial:ℝ)^2) ≤ D*(D^j*(j.factorial:ℝ)^2) :=
    mul_le_mul pay (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a₀ angle _) (sq_nonneg _))
      (mul_nonneg (pow_nonneg a₀ _) (sq_nonneg _)) d₀
  exact spatialGevreyL2_mono (by positivity) (by positivity : 0 ≤ 2*(2*max A Rm))
    (mul_le_mul_of_nonneg_right mono (sq_nonneg μ)) radius bound

end ChaplyginBlowup.Seed
