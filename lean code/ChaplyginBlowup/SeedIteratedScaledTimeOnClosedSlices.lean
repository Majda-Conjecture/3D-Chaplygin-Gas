import ChaplyginBlowup.SeedScaledTimeOnClosedSlices

/-! Finite iteration of the phase-graph time operator on one closed
physical cylinder. One application spends one time derivative. A common
exponent covers each intermediate level for the same field and phase. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem ClosedProfileSliceBounds.mono {T R R' : ℝ} {b b' : ℕ} {F : SoundProfile}
    (h : ClosedProfileSliceBounds T R b F) (hr : 0 ≤ R) (hrr : R ≤ R') (hb : b' ≤ b) :
    ClosedProfileSliceBounds T R' b' F := by
  intro t i hi j θ
  have nonneg : 0 ≤ R^j * (j.factorial : ℝ)^2 := mul_nonneg (pow_nonneg hr _) (sq_nonneg _)
  exact spatialGevreyL2_mono (mul_nonneg hr nonneg) hr
    (mul_le_mul hrr (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hrr j) (sq_nonneg _))
      nonneg (hr.trans hrr)) hrr (h t i (hi.trans hb) j θ)

theorem iterated_scaled_time_on_closed_slices (levels b q : ℕ) {H Rc : ℝ} (hh : 0 ≤ H) (hc : 0 ≤ Rc) :
    ∃ p : ℕ, ∀ X ≥ (2:ℝ), ∀ {T r : ℝ}, 0 < T → 0 ≤ r → r ≤ 1 →
    ∀ (φ : SpaceTime → ℝ) (F : SoundProfile),
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let c (z : SpaceTime) := fderivWithin ℝ φ S z (1,0)
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ F Ω →
    (∀ (t : Icc (0:ℝ) T) k, k ≤ b+levels → SpatialGevreySup
      (fun x => orderedDerivativeWithin S (List.replicate k ((1,0):SpaceTime)) c (t,x)) H Rc) →
    ClosedProfileSliceBounds T (X^q) (b+levels) F →
    ∀ i ≤ levels, ContDiffOn ℝ ∞ (((phaseScaledTimeOperatorWithin S r φ)^[i]) F) Ω ∧
      ClosedProfileSliceBounds T (X^p) b (((phaseScaledTimeOperatorWithin S r φ)^[i]) F) := by
  induction levels generalizing b with
  | zero =>
    refine ⟨q,?_⟩
    intro X hx T r ht hr unit φ F S Ω c sφ sF coeff grades i hi
    have eq := Nat.eq_zero_of_le_zero hi
    subst i
    exact ⟨sF,grades⟩
  | succ n ih =>
    obtain ⟨a,previous⟩ := ih (b+1)
    obtain ⟨v,step⟩ := scaled_time_on_closed_slices b a hh hc
    refine ⟨max a v,?_⟩
    intro X hx T r ht hr unit φ F S Ω c sφ sF coeff grades i hi
    have x₁ := one_le_two.trans hx
    have x₀ := zero_le_one.trans x₁
    have layers := previous X hx ht hr unit φ F sφ sF
      (fun t k hk => coeff t k (by omega))
      (fun t k hk => grades t k (by omega))
    by_cases low : i ≤ n
    · obtain ⟨reg,jet⟩ := layers i low
      exact ⟨reg,jet.mono (pow_nonneg x₀ _) (pow_le_pow_right₀ x₁ (le_max_left _ _)) (Nat.le_succ b)⟩
    · have last : i = n+1 := by omega
      subst i
      obtain ⟨reg,jet⟩ := layers n le_rfl
      rw [Function.iterate_succ_apply']
      have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
      have next := step X hx ht hr unit φ _ sφ reg (fun t k hk => coeff t k (by omega)) jet
      exact ⟨phaseScaledTimeOperatorWithin_smooth unique r sφ reg,
        next.mono (pow_nonneg x₀ _) (pow_le_pow_right₀ x₁ (le_max_right _ _)) le_rfl⟩

end ChaplyginBlowup.Seed
