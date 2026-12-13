import ChaplyginBlowup.SeedGevreyWordLimit
import ChaplyginBlowup.SeedGevreyWordProducts

/-! The radius-shrink proof is adapted from Euler/GevreyRadiusReduction.lean,
revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd (MIT).
Here the new spatial derivative is appended to the actual Cartesian word. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Seed

/-- A fixed exponential absorbs the square introduced by one factorial shift. -/
theorem successor_square_le_four_two_pow (n : ℕ) :
    ((n+1 : ℕ) : ℝ)^2 ≤ 4*(2 : ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n; norm_num
    by_cases h1 : n = 1
    · subst n; norm_num
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hs : ((n+1+1 : ℕ) : ℝ)^2 ≤ 2*((n+1 : ℕ) : ℝ)^2 := by
      push_cast
      nlinarith [sq_nonneg ((n : ℝ)-2)]
    calc
      _ ≤ 2*((n+1 : ℕ) : ℝ)^2 := hs
      _ ≤ 2*(4*(2 : ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem weight_half_le_shift (R : ℝ) (hR : 0 < R) (n : ℕ) :
    seedGevreyWeight (R/2) n ≤ (4/R)*seedGevreyWeight R (n+1) := by
  have hn := successor_square_le_four_two_pow n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hp : (0 : ℝ) < (2 : ℝ)^n := by positivity
  unfold seedGevreyWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ R, div_pow]
  have he : (4/R)*(R^n*R/(((n+1 : ℕ) : ℝ)*(n.factorial : ℝ))^2) =
      4*R^n/(((n+1 : ℕ) : ℝ)^2*(n.factorial : ℝ)^2) := by
    field_simp
  rw [he, div_div]
  apply (div_le_div_iff₀ (mul_pos hp (sq_pos_of_pos hf)) (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left hn (mul_nonneg (pow_nonneg hR.le n) (sq_nonneg (n.factorial : ℝ)))
  nlinarith only [hm]

variable {E : Type*} [NormedAddCommGroup E]

theorem gevreyPartialNorm_mono_radius (b N : ℕ) {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R)
    (Y : List (Fin 3) → E) :
    gevreyPartialNorm b N r Y ≤ gevreyPartialNorm b N R Y := by
  unfold gevreyPartialNorm
  apply sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_right _ (gevreyCoordinateNorm_nonneg b m Y)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hR m) (sq_nonneg _)

theorem gevreyCoordinateNorm_derivative_sum (b n : ℕ) (Y : List (Fin 3) → E) :
    (∑ i : Fin 3, gevreyCoordinateNorm b n (fun l => Y (l++[i]))) =
      gevreyCoordinateNorm b (n+1) Y := by
  let a (I : List (Fin 3)) :=
    Real.sqrt (∑ j ∈ range (b+1), ∑ J : Fin j → Fin 3, ‖Y (List.ofFn J++I)‖^2)
  have h (i : Fin 3) : gevreyCoordinateNorm b n (fun l => Y (l++[i])) =
      coordinateWordSum (fun I => a (I++[i])) n := by
    simp only [gevreyCoordinateNorm,coordinateWordSum,a,List.append_assoc]
  simp_rw [h,← coordinateWordSum_snoc]
  rfl

theorem gevreyPartialNorm_derivative_half (b N : ℕ) {r : ℝ} (hr : 0 < r)
    (Y : List (Fin 3) → E) :
    (∑ i : Fin 3, gevreyPartialNorm b N (r/2) (fun l => Y (l++[i]))) ≤
      (4/r)*gevreyPartialNorm b (N+1) r Y := by
  calc
    _ = ∑ n ∈ range (N+1), seedGevreyWeight (r/2) n*gevreyCoordinateNorm b (n+1) Y := by
      unfold gevreyPartialNorm
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      rw [← mul_sum,gevreyCoordinateNorm_derivative_sum]
    _ ≤ ∑ n ∈ range (N+1), (4/r)*seedGevreyWeight r (n+1)*gevreyCoordinateNorm b (n+1) Y :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (weight_half_le_shift r hr n)
        (gevreyCoordinateNorm_nonneg b _ Y)
    _ = (4/r)*(∑ n ∈ range (N+1), seedGevreyWeight r (n+1)*gevreyCoordinateNorm b (n+1) Y) := by
      rw [mul_sum]
      exact sum_congr rfl (fun n _ => by ring)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold gevreyPartialNorm
      conv_rhs => rw [sum_range_succ']
      exact le_add_of_nonneg_right
        (mul_nonneg (by unfold seedGevreyWeight; positivity) (gevreyCoordinateNorm_nonneg b 0 Y))

end ChaplyginBlowup.Seed
