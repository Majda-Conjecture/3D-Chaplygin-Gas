import ChaplyginBlowup.SeedPreparedLongitudinalVelocityRemainder
import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates
import ChaplyginBlowup.SeedCompletedStateFixedAngle

/-! The longitudinal velocity uses the same raw remainder and the same
transverse field as the step equation. The extra Jacobian of the
background supplies the second Mach power on the transverse term. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem PreparedFiniteSeedHistory.longitudinal_velocity_on_physical_scale (b qκ p : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ s : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J := velocityJacobian (fun z : SpaceTime => w.v z.1 z.2)
    ∀ (κ : SpaceTime × ℝ → Space) (Rt Rl : SoundProfile),
    ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ Rt Ω →
    (∀ y ∈ Ω, (Rl y).fst = phaseLongitudinal (m y.1) (Rt y).fst+
      (2:ℝ) • phaseLongitudinal (m y.1) (J y.1 (κ y))) →
    (∀ (t : I) i, i ≤ b → ∀ j (l : List (Fin 3)), ProfileMixedBounds (profileMixedJet T κ t i j l)
      (μ^(if i=0 then 1 else 2 : ℕ)*(X^(qκ*(l.length+j+1))*((l.length+j).factorial:ℝ)^2))) →
    (∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T (fun y => (Rt y).fst) t i j θ)
      ((X^p*((X^p)^j*(j.factorial:ℝ)^2))*μ^2) (X^p)) →
    ∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T (fun y => (Rl y).fst) t i j θ)
      ((X^s*((X^s)^j*(j.factorial:ℝ)^2))*μ^2) (X^s) := by
  obtain ⟨C,D,Hj,Rj,hC,hD,hj,rj,project⟩ := longitudinal_velocity_remainder_mixed b
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) hB hR hP hr hM hMt
  let k := max p qκ
  let Z (X : ℝ) := X^k
  let ang (X : ℝ) := 4*Z X
  let price (X : ℝ) := C*(Z X+2*((2:ℝ)^b*‖ContinuousLinearMap.id ℝ Op‖*Hj*Z X))
  let rad (X : ℝ) := 2*max D (2*max Rj (ang X))
  have z : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow k
  have aa : HasSeedScalePowerBound ang := (HasSeedScalePowerBound.const _).mul z
  have rr : HasSeedScalePowerBound rad := (HasSeedScalePowerBound.const _).mul
    ((HasSeedScalePowerBound.const _).max ((HasSeedScalePowerBound.const _).mul ((HasSeedScalePowerBound.const _).max aa)))
  have pr : HasSeedScalePowerBound price := (HasSeedScalePowerBound.const _).mul
    (z.add ((HasSeedScalePowerBound.const 2).mul ((HasSeedScalePowerBound.const _).mul z)))
  obtain ⟨s,cap⟩ := pr.max (aa.max rr)
  refine ⟨s,?_⟩
  intro X hX τ μ hτ hμ hu N w φ m a P₂ V K hist T I S Ω J κ Rt Rl sk st law trans raw t i hi j θ
  let weight := (ang X)^j*(j.factorial:ℝ)^2
  let H := Z X*weight
  have x₁ := one_le_two.trans hX
  have hx := zero_le_one.trans x₁
  have z₀ : 0 ≤ Z X := pow_nonneg hx _
  have a₀ : 0 ≤ ang X := mul_nonneg (by norm_num) z₀
  have w₀ : 0 ≤ weight := mul_nonneg (pow_nonneg a₀ _) (sq_nonneg _)
  have hH : 0 ≤ H := mul_nonneg z₀ w₀
  have pz : X^p ≤ Z X := pow_le_pow_right₀ x₁ (le_max_left p qκ)
  have pa : X^p ≤ ang X := pz.trans (le_mul_of_one_le_left z₀ (by norm_num))
  have proj := project hτ hμ hu hist κ Rt Rl sk st law t j θ hH hH a₀
  have total := proj (fun l hl => by
    have cmp : X^p*((X^p)^j*(j.factorial:ℝ)^2) ≤ H := mul_le_mul pz (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hx _) pa j)
      (sq_nonneg _)) (mul_nonneg (pow_nonneg (pow_nonneg hx _) _) (sq_nonneg _)) z₀
    exact spatialGevreyL2_mono (by positivity) (pow_nonneg hx _) (mul_le_mul_of_nonneg_right cmp (sq_nonneg μ))
      pa (raw t l hl j θ)) (fun l hl => by
    have f := fixed_angle_compatible_radius (div_pos hτ hμ) x₁ (pow_nonneg hμ.le (if l=0 then 1 else 2 : ℕ))
      (le_max_right p qκ) (le_refl (ang X)) t l j θ sk (trans t l hl j)
    have weak : μ^(if l=0 then 1 else 2 : ℕ) ≤ μ := by
      split
      · exact (pow_one μ).le
      · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
    exact spatialGevreyL2_mono (mul_nonneg hH (pow_nonneg hμ.le _)) a₀
      (mul_le_mul_of_nonneg_left weak hH) le_rfl f) i hi
  have xmax := (le_abs_self _).trans (cap X hX)
  have pmax : price X ≤ X^s := (le_max_left _ _).trans xmax
  have amax : ang X ≤ X^s := ((le_max_left _ _).trans (le_max_right _ _)).trans xmax
  have rmax : rad X ≤ X^s := ((le_max_right _ _).trans (le_max_right _ _)).trans xmax
  have pay : C*(H+2*((2:ℝ)^b*‖ContinuousLinearMap.id ℝ Op‖*Hj*H)) ≤ X^s*((X^s)^j*(j.factorial:ℝ)^2) := calc
    _ = price X*weight := by dsimp only [price,H]; ring
    _ ≤ _ := mul_le_mul pmax (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a₀ amax _) (sq_nonneg _))
      w₀ (pow_nonneg hx _)
  exact spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right pay (sq_nonneg μ))
    rmax total

end ChaplyginBlowup.Seed
