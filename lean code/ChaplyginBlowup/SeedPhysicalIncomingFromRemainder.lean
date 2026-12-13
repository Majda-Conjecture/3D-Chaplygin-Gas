import ChaplyginBlowup.SeedPhysicalIncomingSoundFromSlices
import ChaplyginBlowup.SeedPhysicalIncomingVelocityFromSlices
import ChaplyginBlowup.SeedPreparedLongitudinalAllTime
import ChaplyginBlowup.SeedCompletedStateFixedAngle
import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates

/-! Take the normalized angular primitive of the same longitudinal
remainder in the two acoustic components. The undifferentiated scalar
residual gives the linear Mach bound for the incoming velocity. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Angle

theorem PreparedFiniteSeedHistory.incoming_from_physical_remainder (b pv pc : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ q : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
    ∀ (F U : SoundProfile) {J : Set Space}, IsCompact J → ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ S, z.2 ∉ J → ∀ θ, F (z,θ) = 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) period ∧ averageOf period (fun θ => F (z,θ)) = 0) →
    (∀ e ∈ Ω, U e = -phaseAcousticInverse (c e.1) (m e.1) (normalizedPrimitive period (fun θ => F (e.1,θ)) e.2)) →
    (∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T (fun e => (F e).fst) t i j θ)
      ((X^pv*((X^pv)^j*(j.factorial:ℝ)^2))*μ^2) (X^pv)) →
    (∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T (fun e => (F e).snd) t i j θ)
      ((X^pc*((X^pc)^j*(j.factorial:ℝ)^2))*μ^(if i=0 then 1 else 2 : ℕ)) (X^pc)) →
    IncomingProfileMixedGrades T X μ b q U := by
  obtain ⟨H,D,hH,hD,mult⟩ := longitudinal_multiplier_time_grades b (speed := speed)
    (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  have fp (k : ℕ) : HasSeedScalePowerBound (fun x : ℝ => x^k) := HasSeedScalePowerBound.coordinate.pow k
  obtain ⟨vc,velocity⟩ := physical_mixed_incoming_velocity_of_sound_slices b (fp pc) (fp pc) (fp pc) hH.le hD.le
  obtain ⟨sc,sound⟩ := physical_mixed_incoming_sound_of_velocity_slices b (fp pv) (fp pv) (fp pv) hH.le hD.le
  refine ⟨max vc sc,?_⟩
  intro X hX τ μ hτ hμ hu N w φ m a P₂ V K hist T I S Ω c F U J cJ sF off per form rv rc
  have x₁ := one_le_two.trans hX
  have x₀ := zero_le_one.trans x₁
  have t₀ := div_pos hτ hμ
  have g := mult hτ hμ hu hist
  have grade (i : ℕ) : (if i=0 then 1 else 2 : ℕ) = 1+(if i=0 then 0 else 1) := by
    by_cases hi : i=0 <;> simp [hi]
  have vel := velocity X hX (pow_nonneg x₀ _) (one_le_pow₀ x₁) (pow_nonneg x₀ _) t₀ hμ.le hu c m F U
    cJ g.2.1 sF off per form (fun t i hi => (g.2.2 t i hi).2) (fun t i hi j θ => by
      change SpatialGevreyL2 (profileTimeAngleSlice T (fun y => (F y).snd) t i j θ)
        ((X^pc*((X^pc)^j*(j.factorial:ℝ)^2))*μ^(1+(if i=0 then 0 else 1 : ℕ))) (X^pc)
      rw [← grade i]
      exact rc t i hi j θ)
  have snd := sound X hX (pow_nonneg x₀ _) (one_le_pow₀ x₁) (pow_nonneg x₀ _) t₀ c m F U
    cJ g.2.1 sF off per form (fun t i hi => spatialGevreySup_mono
      (mul_nonneg hH.le (pow_nonneg hμ.le _)) hD.le
      (mul_le_of_le_one_right hH.le (pow_le_one₀ hμ.le hu)) le_rfl (g.2.2 t i hi).2) rv
  intro t i hi j l size
  have v := (vel t i hi j l).2
  have s := (snd t i hi j l).2
  rw [grade i]
  exact ⟨v.mono (mixed_rate_enlarge_exponent x₁ (pow_nonneg hμ.le _) (le_max_left vc sc) l.length j),
    s.mono (mixed_rate_enlarge_exponent x₁ (sq_nonneg μ) (le_max_right vc sc) l.length j)⟩

end ChaplyginBlowup.Seed
