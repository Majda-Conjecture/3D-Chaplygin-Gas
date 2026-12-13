import ChaplyginBlowup.ShellKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-! Express the volume bounds for nonadjacent annuli in terms of their radii and sum the two weighted geometric series. -/
noncomputable section
open MeasureTheory Function
open scoped ENNReal

namespace ChaplyginBlowup.Dyadic

private def ballBound (r : ℝ) := (32 * Real.pi / 3) * r^3

private theorem shell_root_volume (j : ℤ) :
    volume (shell j) ^ (1/2:ℝ) ≤ ENNReal.ofReal (Real.sqrt (ballBound (radius j))) := by
  have hr := radius_pos j
  have hb : 0 ≤ ballBound (radius j) := by unfold ballBound; positivity
  have hv : volume (shell j) ≤ ENNReal.ofReal (ballBound (radius j)) := by
    apply (shell_volume j).trans_eq
    rw [← ENNReal.ofReal_pow (by positivity) 3, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold ballBound
    ring
  rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hb (by norm_num)]
  exact ENNReal.rpow_le_rpow hv (by norm_num)

private theorem sqrt_cube_square (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x ^ 3)^2 = x^3 := by
  calc
    _ = ((Real.sqrt x)^2)^3 := by ring
    _ = _ := by rw [Real.sq_sqrt hx]

private theorem radius_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (8 / (Real.pi*b^3)) * Real.sqrt (ballBound a) * Real.sqrt (ballBound b) =
    (256/3 : ℝ) * (Real.sqrt (a/b))^3 := by
  have h₁ : 0 ≤ ballBound a := by unfold ballBound; positivity
  have h₂ : 0 ≤ ballBound b := by unfold ballBound; positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂, sqrt_cube_square _ (div_nonneg ha.le hb.le)]
  unfold ballBound
  field_simp [Real.pi_ne_zero, hb.ne']
  ring

def sizeRatio (i j : ℤ) : ℝ := min (radius i) (radius j) / max (radius i) (radius j)

/-- For nonadjacent annuli the Newton kernel integral decays as the ratio of the smaller radius to the larger one raised to the power 3/2. -/
theorem off_diagonal_decay {i j : ℤ} (hsep : i+2 ≤ j ∨ j+2 ≤ i) {H : Space → Space}
    (hH : AEStronglyMeasurable H volume) :
    eLpNorm (shellIntegral i H) 2 (volume.restrict (shell j)) ≤
      ENNReal.ofReal ((256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3) *
        eLpNorm H 2 (volume.restrict (shell i)) := by
  have hi := radius_pos i
  have hj := radius_pos j
  have hp : 0 ≤ farBound i j := by unfold farBound; positivity
  have he : farBound i j * Real.sqrt (ballBound (radius j)) * Real.sqrt (ballBound (radius i)) =
      (256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3 := by
    rcases le_total (radius i) (radius j) with hij | hji
    · simpa only [farBound,sizeRatio,max_eq_right hij,min_eq_left hij,mul_right_comm] using radius_factor hi hj
    · simpa only [farBound,sizeRatio,max_eq_left hji,min_eq_right hji] using radius_factor hj hi
  apply (off_diagonal hsep hH).trans
  apply mul_le_mul_left
  calc
    _ ≤ ENNReal.ofReal (farBound i j) * ENNReal.ofReal (Real.sqrt (ballBound (radius j))) *
        ENNReal.ofReal (Real.sqrt (ballBound (radius i))) :=
      mul_le_mul' (mul_le_mul_right (shell_root_volume j) _) (shell_root_volume i)
    _ = _ := by rw [← he, ENNReal.ofReal_mul (mul_nonneg hp (Real.sqrt_nonneg _)), ENNReal.ofReal_mul hp]

/-- Multiplying by √R and dividing by √S gives (R/S)² for R ≤ S and S/R for R > S. -/
theorem weighted_ratio {R S : ℝ} (hR : 0 < R) (hS : 0 < S) :
    Real.sqrt R * Real.sqrt (min R S / max R S)^3 =
    Real.sqrt S * (if R ≤ S then (R/S)^2 else S/R) := by
  by_cases h : R ≤ S
  · rw [if_pos h, min_eq_left h, max_eq_right h]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hS.le,
      sqrt_cube_square _ (div_nonneg hR.le hS.le)]
    field_simp [hS.ne']
  · have h' : S ≤ R := (lt_of_not_ge h).le
    rw [if_neg h, min_eq_right h', max_eq_left h']
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hS.le,
      sqrt_cube_square _ (div_nonneg hS.le hR.le)]
    field_simp [hR.ne']

def column (k : ℤ) : ℝ≥0∞ :=
  Int.rec (fun n => (1/2 : ℝ≥0∞)^n) (fun n => (1/4 : ℝ≥0∞)^(n+1)) k

private theorem column_eq (k : ℤ) :
    ENNReal.ofReal (if k ≤ 0 then (radius k)^2 else (radius k)⁻¹) = column k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => norm_num [radius, column]
    | succ n =>
      rw [if_neg (show ¬ (Int.ofNat (n+1) ≤ 0) by
        rw [Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_one]
        omega)]
      change ENNReal.ofReal (((2:ℝ)^(n+1))⁻¹) = (1/2 : ℝ≥0∞)^(n+1)
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
      simp [one_div, ENNReal.inv_pow]
  | negSucc n =>
    rw [if_pos (show Int.negSucc n ≤ 0 by omega)]
    change ENNReal.ofReal (((2:ℝ)^Int.negSucc n)^2) = (1/4:ℝ≥0∞)^(n+1)
    rw [zpow_negSucc]
    have h : (((2:ℝ)^(n+1))⁻¹)^2 = (1/4:ℝ)^(n+1) := by
      calc
        _ = (((2:ℝ)⁻¹)^(n+1))^2 :=
          congrArg (fun a : ℝ => a^2) (inv_pow (2:ℝ) (n+1)).symm
        _ = (((2:ℝ)⁻¹)^2)^(n+1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = _ := by norm_num
    rw [h, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num

/-- The output weight times the radial decay factor equals the input weight times a geometric factor depending only on the difference of the annular indices. -/
theorem weight_decay (i j : ℤ) :
    weight j * ENNReal.ofReal ((Real.sqrt (sizeRatio i j))^3) = weight i * column (j-i) := by
  have hij : (radius j ≤ radius i) ↔ j-i ≤ 0 := by
    simp only [radius, zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2), sub_nonpos]
  have hr : radius (j-i) = radius j / radius i := zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0) j i
  have hc : ENNReal.ofReal (if radius j ≤ radius i then (radius j/radius i)^2 else radius i/radius j) =
      column (j-i) := by
    rw [← column_eq, hr]
    by_cases h : radius j ≤ radius i
    · simp [h, hij.mp h]
    · simp [h, mt hij.mpr h]
  unfold weight sizeRatio
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), min_comm (radius i) (radius j),
    max_comm (radius i) (radius j), weighted_ratio (radius_pos j) (radius_pos i),
    ENNReal.ofReal_mul (Real.sqrt_nonneg _), hc]

theorem column_sum : ∑' k, column k = (7/3 : ℝ≥0∞) := by
  unfold column
  rw [tsum_int_rec ENNReal.summable ENNReal.summable,
    ENNReal.tsum_geometric, ENNReal.tsum_geometric_add_one]
  norm_num
  have h4 : (4 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  have hs : (1 : ℝ≥0∞) - 4⁻¹ ≠ 0 := (tsub_pos_of_lt h4).ne'
  have hfin : (4 : ℝ≥0∞)⁻¹ * (1 - 4⁻¹)⁻¹ ≠ ∞ := by finiteness
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_add (a := 2) (by norm_num) hfin, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le h4.le ENNReal.one_ne_top]

theorem column_sum_at (i : ℤ) : ∑' j, column (j-i) = (7/3 : ℝ≥0∞) :=
  ((Equiv.subRight i).tsum_eq column).trans column_sum

theorem sum_columns (f : ℤ → ℝ≥0∞) :
    (∑' j : ℤ, ∑' i : ℤ, column (j-i)*f i) = (7/3 : ℝ≥0∞) * ∑' i, f i := by
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, column_sum_at, ENNReal.tsum_mul_left]

/-- Sum the radius-ratio estimates over annuli. The input and output norms may be spatial or spacetime L² norms. -/
theorem sum_far_bounds (i : ℤ) (input : ℝ≥0∞) (output : ℤ → ℝ≥0∞)
    (hbound : ∀ j : ℤ, i+2 ≤ j ∨ j+2 ≤ i →
      output j ≤ ENNReal.ofReal ((256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3) * input) :
    (∑' j : ℤ, if i+2 ≤ j ∨ j+2 ≤ i then weight j * output j else 0) ≤
      ENNReal.ofReal (256/3 : ℝ) * (7/3 : ℝ≥0∞) * (weight i * input) := by
  let d := weight i * input
  calc
    _ ≤ ∑' j : ℤ, ENNReal.ofReal (256/3 : ℝ) * (column (j-i) * d) := by
      apply ENNReal.tsum_le_tsum
      intro j
      split
      next h =>
        calc
          _ ≤ weight j * (ENNReal.ofReal ((256/3 : ℝ) * (Real.sqrt (sizeRatio i j))^3) * input) :=
            mul_le_mul_right (hbound j h) _
          _ = ENNReal.ofReal (256/3 : ℝ) * ((weight j * ENNReal.ofReal ((Real.sqrt (sizeRatio i j))^3)) *
              input) := by
            rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (256/3 : ℝ))]
            ac_rfl
          _ = _ := by rw [weight_decay]; unfold d; ac_rfl
      next => exact zero_le
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, column_sum_at, mul_assoc]

/-- For a fixed input annulus, the weighted contributions of the Newton kernel to all nonadjacent output annuli are summable. -/
theorem far_shell_sum (i : ℤ) {H : Space → Space} (hH : AEStronglyMeasurable H volume) :
    (∑' j : ℤ, if i+2 ≤ j ∨ j+2 ≤ i then
      weight j * eLpNorm (shellIntegral i H) 2 (volume.restrict (shell j)) else 0) ≤
    ENNReal.ofReal (256/3 : ℝ) * (7/3 : ℝ≥0∞) *
      (weight i * eLpNorm H 2 (volume.restrict (shell i))) :=
  sum_far_bounds i _ _ fun _ h => off_diagonal_decay h hH

end ChaplyginBlowup.Dyadic
