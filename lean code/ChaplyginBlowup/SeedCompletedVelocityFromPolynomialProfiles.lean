import ChaplyginBlowup.SeedVelocitySumPhysicalInputs
import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates
import ChaplyginBlowup.SeedPolynomialPhysicalMixedNorm

/-! The completed velocity is the sum of its incoming velocity, the
velocity of the same mean, and the transverse correction. Its mixed
physical bounds use one scale exponent independent of the Mach grade. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem completed_velocity_from_polynomial_profiles (q qκ qL : ℕ) :
    ∃ u : ℕ, ∀ X ≥ (2:ℝ), ∀ {T ε : ℝ}, 0 < T → 0 ≤ ε →
    ∀ (t : Icc (0:ℝ) T) (i j : ℕ) (P : SoundProfile) (L : SpaceTime → SoundState)
      (κ : SpaceTime × ℝ → Space),
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let size (k : ℕ) (l : List (Fin 3)) := X^(k*(l.length+j+1))*((l.length+j).factorial:ℝ)^2
    ContDiffOn ℝ ∞ P Ω → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ κ Ω →
    (∀ l, ProfileMixedBounds (profileMixedJet T (fun e => (P e).fst) t i j l) (ε*size q l)) →
    SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (X^qL*ε) (X^qL) →
    (∀ l, ProfileMixedBounds (profileMixedJet T κ t i j l) (ε*size qκ l)) →
    ∀ l, ProfileMixedBounds (profileMixedJet T (fun e => (P e).fst+(L e.1).fst+κ e) t i j l)
      (ε*size u l) := by
  let k := max q qκ
  let Z (x : ℝ) := x^k
  let H (x : ℝ) := x^qL
  let A (x : ℝ) := Z x+‖WithLp.sndL 2 ℝ ℝ Space‖*H x+Z x
  let B (x : ℝ) := 16*Z x
  let R (x : ℝ) := max (4*Z x) (max (H x) (4*Z x))
  have pZ : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow k
  have pH : HasSeedScalePowerBound H := HasSeedScalePowerBound.coordinate.pow qL
  have p4 : HasSeedScalePowerBound (fun x => 4*Z x) := (HasSeedScalePowerBound.const 4).mul pZ
  have pA : HasSeedScalePowerBound A := (pZ.add ((HasSeedScalePowerBound.const _).mul pH)).add pZ
  have pB : HasSeedScalePowerBound B := (HasSeedScalePowerBound.const 16).mul pZ
  obtain ⟨u,budget⟩ := polynomial_mixed_bound_of_physical_slices (F := Space) pA pB (p4.max (pH.max p4))
  refine ⟨u,?_⟩
  intro X hX T ε hT hε t i j P L κ S Ω size sP sL sκ p mean tr
  let U (e : SpaceTime × ℝ) := (P e).fst+(L e.1).fst+κ e
  have sU : ContDiffOn ℝ ∞ U Ω :=
    (sP.fst.add (sL.fst.comp contDiff_fst.contDiffOn (fun _ hy => hy.1))).add sκ
  have x₁ := one_le_two.trans hX
  have x₀ := zero_le_one.trans x₁
  have z₀ : 0 ≤ Z X := pow_nonneg x₀ _
  have h₀ : 0 ≤ H X := pow_nonneg x₀ _
  have a₀ : 0 ≤ A X := by dsimp only [A]; positivity
  have b₀ : 0 ≤ B X := mul_nonneg (by norm_num) z₀
  have r₀ : 0 ≤ R X := (mul_nonneg (by norm_num) z₀).trans (le_max_left _ _)
  apply budget X hX a₀ b₀ r₀ hT hε t i j U sU
  have trslice (θ : ℝ) := fixed_angle_compatible_radius hT x₁ hε (le_max_right q qκ)
    (show 4*X^k ≤ 4*Z X from le_rfl) t i j θ sκ tr
  have total := velocity_sum_from_physical_inputs hT x₀ hε h₀ z₀
    (show 0 ≤ 4*Z X from mul_nonneg (by norm_num) z₀)
    t i j k P L κ sP sL sκ (fun l => (p l).mono (mixed_rate_enlarge_exponent x₁ hε
      (le_max_left q qκ) l.length j)) mean (fun θ => by
      have angle : (4*Z X)^j ≤ (16*Z X)^j := pow_le_pow_left₀ (mul_nonneg (by norm_num) z₀)
        (by linarith only [z₀]) j
      apply spatialGevreyL2_mono (by positivity) (by positivity) _ le_rfl (trslice θ)
      calc
        _ ≤ (Z X*((16*Z X)^j*(j.factorial:ℝ)^2))*ε := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right angle (sq_nonneg _)) z₀) hε
        _ = _ := by ring)
  intro θ
  simpa only [U,A,B,R,mul_comm ε] using total θ

end ChaplyginBlowup.Seed
