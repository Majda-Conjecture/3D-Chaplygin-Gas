import ChaplyginBlowup.SeedPeriodicSourceDerivativeSlices

/-! The undifferentiated state is available in the supremum norm; the
actual differentiated factor in each lower order product is available
in spatial L². Angle derivatives change the angle constant separately
from the spatial radius. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem CompletedProfileMixedGrades.source_factor_slices {T X μ : ℝ} (hT : 0 < T)
    (hx : 0 ≤ X) (hμ : 0 ≤ μ) (hu : μ ≤ 1) {b q : ℕ} {U : SoundProfile}
    (g : CompletedProfileMixedGrades T X μ b q U) (t : Icc (0:ℝ) T) (i : ℕ) (hi : i ≤ b) (j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z := X^q
    let R := 4*Z
    let D := 4*R
    let A := (‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖)*Z
    let J (y : SpaceTime × ℝ) := fderiv ℝ (fun x => U ((y.1.1,x),y.2)) y.1.2
    let W := D^j*(j.factorial:ℝ)^2
    ContDiffOn ℝ ∞ U Ω →
    SpatialGevreySup (profileTimeAngleSlice T U t i j θ) ((A*μ)*W) D ∧
    (∀ h : Fin 3, SpatialGevreyL2 (profileTimeAngleSlice T (fun y => J y (axis h)) t i j θ)
      (((D*A)*μ)*W) D) ∧
    SpatialGevreyL2 (profileTimeAngleSlice T (fun y => fderivWithin ℝ U Ω y (0,1)) t i j θ)
      (((D*A)*μ)*W) D := by
  intro S Ω Z R D A J W smooth
  have z₀ : 0 ≤ Z := pow_nonneg hx _
  have r₀ : 0 ≤ R := mul_nonneg (by norm_num) z₀
  have a₀ : 0 ≤ A := mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) z₀
  have d₀ : 0 ≤ D := mul_nonneg (by norm_num) r₀
  have grow : R ≤ D := by dsimp only [D]; linarith only [r₀]
  have scale (k : ℕ) : (‖inl ℝ Space ℝ‖+‖inr ℝ Space ℝ‖)*(μ*Z*R^k*(k.factorial:ℝ)^2) =
      (A*μ)*R^k*(k.factorial:ℝ)^2 := by dsimp only [A]; ring
  have fixed (k : ℕ) := g.fixed_angle_state hT hx hμ hu t i hi k θ smooth
  have deriv := profile_source_derivative_slice_bounds hT (mul_nonneg a₀ hμ) r₀ r₀ t U i j θ smooth
    (fun k => by simpa only [← scale k] using (fixed k).1)
  have weight := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r₀ grow j) (sq_nonneg (j.factorial:ℝ))
  have cap : (A*μ)*R^j*(j.factorial:ℝ)^2 ≤ (A*μ)*W := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left weight (mul_nonneg a₀ hμ)
  constructor
  · apply spatialGevreySup_mono (by positivity) r₀ _ grow (fixed j).2
    exact (scale j).le.trans cap
  constructor
  · intro h
    apply spatialGevreyL2_mono (mul_nonneg d₀ (mul_nonneg (mul_nonneg (mul_nonneg a₀ hμ)
      (pow_nonneg r₀ _)) (sq_nonneg _))) d₀ _ le_rfl (deriv.1 h)
    exact (mul_le_mul_of_nonneg_left cap d₀).trans_eq (by ring)
  · apply spatialGevreyL2_mono (by positivity) r₀ _ grow deriv.2
    dsimp only [W,D]
    exact le_of_eq (by ring)

end ChaplyginBlowup.Seed
