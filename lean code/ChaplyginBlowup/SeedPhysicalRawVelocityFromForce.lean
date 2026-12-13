import ChaplyginBlowup.SeedRawVelocityMixedGrade
import ChaplyginBlowup.SeedCompatibleFixedAngleMixedRates
import ChaplyginBlowup.SeedPreparedLongitudinalVelocityRemainder
import ChaplyginBlowup.SeedCompletedStateFixedAngle

/-! The cancelled source and the physical incoming velocity control the
actual unprojected velocity remainder. The one extra time derivative
is used only on the incoming velocity in its material derivative. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem PreparedFiniteSeedHistory.raw_velocity_on_physical_scale (b q p : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ s : ℕ, ∀ X ≥ (2:ℝ), ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := w.v z.1 z.2
    ∀ (U Rt : SoundProfile) (f : SpaceTime × ℝ → Space),
    ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ Rt Ω →
    EqOn (fun y => (Rt y).fst) (fun y => f y+(((fderivWithin ℝ U Ω y) ((1,v y.1),0)).fst+
      (velocityJacobian v y.1).adjoint (U y).fst)) Ω →
    IncomingProfileMixedGrades T X μ (b+1) q U →
    (∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T f t i j θ)
      ((X^p*((X^p)^j*(j.factorial:ℝ)^2))*μ^2) (X^p)) →
    ∀ (t : I) i, i ≤ b → ∀ j θ, SpatialGevreyL2 (profileTimeAngleSlice T (fun y => (Rt y).fst) t i j θ)
      ((X^s*((X^s)^j*(j.factorial:ℝ)^2))*μ^2) (X^s) := by
  obtain ⟨Hv,Rv,hv,rv,velocity⟩ := velocity_time_sup_grades b (speed := speed) (A := A) (Q := Q)
    (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let k := max q p
  let Z (X : ℝ) := X^k
  let ang (X : ℝ) := 4*Z X
  let rad (X : ℝ) := max (4*Rv) (ang X)
  let cap := max Hv (12*Rv*Hv)
  let L := ∑ h : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj h : Space →L[ℝ] ℝ)‖
  let idn := ‖ContinuousLinearMap.id ℝ Op‖
  let ad : Op →L[ℝ] Op := (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let price (X : ℝ) := Z X+(Z X+(2:ℝ)^b*L*cap*(4*rad X*Z X))+(2:ℝ)^b*idn*‖ad‖*cap*Z X
  have z : HasSeedScalePowerBound Z := HasSeedScalePowerBound.coordinate.pow k
  have ag : HasSeedScalePowerBound ang := (HasSeedScalePowerBound.const 4).mul z
  have rd : HasSeedScalePowerBound rad := (HasSeedScalePowerBound.const _).max ag
  have fg : HasSeedScalePowerBound price := by
    dsimp only [price]
    repeat' first | assumption | exact HasSeedScalePowerBound.const _ | apply HasSeedScalePowerBound.add
                  | apply HasSeedScalePowerBound.mul
  obtain ⟨s,pay⟩ := fg.max (ag.max ((HasSeedScalePowerBound.const 8).mul rd))
  refine ⟨s,?_⟩
  intro X hX τ μ hτ hμ hu N w φ m a P₂ V K hist T I S Ω v U Rt f sU sR law inc src t i hi j θ
  have hT := div_pos hτ hμ
  have x₁ := one_le_two.trans hX
  have hx := zero_le_one.trans x₁
  have z₀ : 0 ≤ Z X := pow_nonneg hx _
  have ag₀ : 0 ≤ ang X := mul_nonneg (by norm_num) z₀
  have cap₀ : 0 ≤ cap := hv.le.trans (le_max_left _ _)
  have r₀ : 0 ≤ rad X := ag₀.trans (le_max_right _ _)
  have xz : X^p ≤ Z X := pow_le_pow_right₀ x₁ (le_max_right q p)
  have za : Z X ≤ ang X := le_mul_of_one_le_left z₀ (by norm_num)
  have xmax := (le_abs_self _).trans (pay X hX)
  have pmax : price X ≤ X^s := (le_max_left _ _).trans xmax
  have amax : ang X ≤ X^s := ((le_max_left _ _).trans (le_max_right _ _)).trans xmax
  have rmax : 8*rad X ≤ X^s := ((le_max_right _ _).trans (le_max_right _ _)).trans xmax
  let weight := (ang X)^j*(j.factorial:ℝ)^2
  let value := Z X*weight
  have w₀ : 0 ≤ weight := mul_nonneg (pow_nonneg ag₀ _) (sq_nonneg _)
  have val₀ : 0 ≤ value := mul_nonneg z₀ w₀
  have Ln : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have id₀ : 0 ≤ idn := norm_nonneg (ContinuousLinearMap.id ℝ Op)
  have vx := velocity hτ hμ hu hist
  have sv : ContDiffOn ℝ ∞ v S := hist.2.2.2.2.2.2.1.fst
  have weak (l : ℕ) : μ^(if l=0 then 1 else 2 : ℕ) ≤ μ := by
    split
    · exact (pow_one μ).le
    · simpa only [sq,mul_one] using mul_le_mul_of_nonneg_left hu hμ.le
  have g (l : ℕ) (hl : l ≤ b+1) := fixed_angle_compatible_radius hT x₁
    (pow_nonneg hμ.le (if l=0 then 1 else 2 : ℕ)) (le_max_left q p) (le_max_right (4*Rv) (ang X))
    t l j θ sU.fst (fun w => (inc t l hl j w).1)
  have fg' : SpatialGevreyL2 (profileTimeAngleSlice T f t i j θ) (value*μ^2) (8*rad X) := by
    have cmp : X^p*((X^p)^j*(j.factorial:ℝ)^2) ≤ value := mul_le_mul xz (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hx _) (xz.trans za) j)
      (sq_nonneg _)) (mul_nonneg (pow_nonneg (pow_nonneg hx _) _) (sq_nonneg _)) z₀
    exact spatialGevreyL2_mono (by positivity) (pow_nonneg hx _) (mul_le_mul_of_nonneg_right cmp (sq_nonneg μ))
      (((xz.trans za).trans (le_max_right _ _)).trans (le_mul_of_one_le_left r₀ (by norm_num))) (src t i hi j θ)
  have out := raw_velocity_mixed_from_cancelled hT r₀ cap₀ val₀ hμ.le t i j θ v U Rt f sv sU sR law
    (fun l hl => by
      have vk := spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_left (weak l) hv.le) le_rfl
        (vx t l (hl.trans hi))
      have jk := spatialJacobian_time_sup_grade hT (mul_nonneg hv.le hμ.le) rv.le l t v sv vk
      exact ⟨spatialGevreySup_mono (by positivity) rv.le (mul_le_mul_of_nonneg_right (le_max_left _ _) hμ.le)
          ((le_mul_of_one_le_left rv.le (by norm_num : (1:ℝ) ≤ 4)).trans (le_max_left _ _)) vk,
        spatialGevreySup_mono (by positivity) (by positivity) ((mul_assoc _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hμ.le)) (le_max_left _ _) jk,
        spatialGevreyL2_mono (by positivity) r₀ (mul_le_mul_of_nonneg_left (weak l) val₀) le_rfl (g l (by omega))⟩)
    (by simpa only [Nat.add_one_ne_zero,if_false] using g (i+1) (by omega)) fg'
  have time := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  have bound : value+(value+(2:ℝ)^i*L*cap*(4*rad X*value))+(2:ℝ)^i*idn*‖ad‖*cap*value ≤
      X^s*((X^s)^j*(j.factorial:ℝ)^2) := calc
    _ ≤ value+(value+(2:ℝ)^b*L*cap*(4*rad X*value))+(2:ℝ)^b*idn*‖ad‖*cap*value := by gcongr
    _ = price X*weight := by dsimp only [value,price]; ring
    _ ≤ _ := mul_le_mul pmax (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ag₀ amax _) (sq_nonneg _))
      w₀ (pow_nonneg hx _)
  exact spatialGevreyL2_mono (by positivity) (by positivity) (mul_le_mul_of_nonneg_right bound (sq_nonneg μ))
    rmax out

end ChaplyginBlowup.Seed
