import ChaplyginBlowup.SeedCompletedVelocityMixedSlice
import ChaplyginBlowup.SeedPhysicalProfileSliceRates

/-! A completed velocity uses the incoming, mean and transverse fields of
one step. Preserve the Mach factor in every physical angle and time slice. -/
noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem velocity_sum_from_physical_inputs {T X ε H K Rκ : ℝ} (hT : 0 < T) (hx : 0 ≤ X)
    (hε : 0 ≤ ε) (hH : 0 ≤ H) (hK : 0 ≤ K) (hr : 0 ≤ Rκ)
    (t : Icc (0:ℝ) T) (i j q : ℕ) (P : SoundProfile) (L : SpaceTime → SoundState)
    (κ : SpaceTime × ℝ → Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let d := List.replicate i ((1,0):SpaceTime)
    let Z := X^q
    let w := (16*Z)^j*(j.factorial:ℝ)^2
    let π := WithLp.sndL 2 ℝ ℝ Space
    let R := max (4*Z) (max H Rκ)
    let read (U : SpaceTime × ℝ → Space) (θ : ℝ) (x : Space) :=
      orderedDerivativeWithin S d (fun z => orderedDerivativeWithin Ω α U (z,θ)) (t,x)
    ContDiffOn ℝ ∞ P Ω → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ κ Ω →
    (∀ l : List (Fin 3), ProfileMixedBounds (profileMixedJet T (fun e => (P e).fst) t i j l)
      (ε*(X^(q*(l.length+j+1))*((l.length+j).factorial:ℝ)^2))) →
    SpatialGevreyL2 (fun x => soundSlabTimeJet S (soundFibreEquiv ∘ L) i (t,x)) (H*ε) H →
    (∀ θ, SpatialGevreyL2 (read κ θ) (ε*(K*w)) Rκ) →
    ∀ θ, SpatialGevreyL2 (read (fun e => (P e).fst+(L e.1).fst+κ e) θ) (ε*((Z+‖π‖*H+K)*w)) R := by
  intro S Ω α d Z w π R read sP sL sκ incoming mean transverse θ
  have hz : 0 ≤ Z := pow_nonneg hx _
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have raw := (fixed_angle_profile_rates hT hx hε t i j q sP.fst incoming θ).1
  have r₁ : 4*Z ≤ R := le_max_left _ _
  have r₂ : H ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have r₃ : Rκ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have bP : ε*Z*(4*Z)^j*(j.factorial:ℝ)^2 ≤ ε*(Z*w) := calc
    _ ≤ ε*Z*(16*Z)^j*(j.factorial:ℝ)^2 := by
      gcongr
      linarith
    _ = _ := by dsimp only [w]; ring
  have p := spatialGevreyL2_mono (by positivity) (by positivity) bP r₁ raw
  have lm := mean_velocity_physical_time_grade hT t i L sL mean
  have angle := mean_force_constant_angle_grade hT t i j θ (fun z => (L z).fst) sL.fst lm
  have bm : (if j=0 then ‖π‖*(H*ε) else 0) ≤ ε*((‖π‖*H)*w) := by
    by_cases hj : j=0
    · simp only [hj,w,ite_true,pow_zero,Nat.factorial_zero,Nat.cast_one,one_pow,mul_one]
      exact le_of_eq (by ring)
    · rw [if_neg hj]; positivity
  have fm := spatialGevreyL2_mono (by split <;> positivity) hH bm r₂ angle
  have gk := spatialGevreyL2_mono (mul_nonneg hε (mul_nonneg hK hw)) hr le_rfl r₃ (transverse θ)
  have all := completed_velocity_mixed_slice hT t i j θ (fun e => (P e).fst) κ (fun z => (L z).fst)
    sP.fst sκ sL.fst p fm gk
  have price : ε*(Z*w)+ε*((‖π‖*H)*w)+ε*(K*w) = ε*((Z+‖π‖*H+K)*w) := by ring
  rw [← price]
  exact all

end ChaplyginBlowup.Seed
