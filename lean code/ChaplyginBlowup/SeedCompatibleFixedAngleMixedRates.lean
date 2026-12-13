import ChaplyginBlowup.SeedPhysicalProfileSliceRates
import ChaplyginBlowup.SeedPolynomialScaleArithmetic
import ChaplyginBlowup.SeedLongitudinalScalarMixedGrade

/-! Use one exponent for the incoming profile and the transverse field.
The embedding into a larger spatial radius keeps the prefactor linear
in the angular Gevrey weight. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem mixed_rate_enlarge_exponent {X ε : ℝ} (hX : 1 ≤ X) (hε : 0 ≤ ε)
    {q k : ℕ} (hq : q ≤ k) (n j : ℕ) :
    ε*(X^(q*(n+j+1))*((n+j).factorial:ℝ)^2) ≤ ε*(X^(k*(n+j+1))*((n+j).factorial:ℝ)^2) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX (Nat.mul_le_mul_right _ hq))
    (sq_nonneg _)) hε

theorem fixed_angle_compatible_radius {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {T X ε R : ℝ} (hT : 0 < T) (hX : 1 ≤ X) (hε : 0 ≤ ε) {q k : ℕ} (hq : q ≤ k)
    (hr : 4*X^k ≤ R) (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) {U : SpaceTime × ℝ → E} :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ U Ω →
    (∀ l : List (Fin 3), ProfileMixedBounds (profileMixedJet T U t i j l)
      (ε*(X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2))) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime))
      (fun z => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) U (z,θ)) (t,x))
      ((X^k*((4*X^k)^j*(j.factorial:ℝ)^2))*ε) R := by
  intro S Ω su src
  have x₀ := zero_le_one.trans hX
  have est := (fixed_angle_profile_rates hT x₀ hε t i j k su
    (fun l => (src l).mono (mixed_rate_enlarge_exponent hX hε hq l.length j)) θ).1
  apply spatialGevreyL2_mono (by positivity) (by positivity) _ hr est
  exact (show ε*X^k*(4*X^k)^j*(j.factorial:ℝ)^2 = (X^k*((4*X^k)^j*(j.factorial:ℝ)^2))*ε by ring).le

theorem longitudinalScalarCost_polynomial (b : ℕ) (A : ℝ) {R : ℝ → ℝ} (pr : HasSeedScalePowerBound R) :
    HasSeedScalePowerBound (fun x => longitudinalScalarCost b (R x) A) := by
  dsimp only [longitudinalScalarCost]
  repeat' first
    | assumption
    | exact HasSeedScalePowerBound.const _
    | apply HasSeedScalePowerBound.add
    | apply HasSeedScalePowerBound.mul

end ChaplyginBlowup.Seed
