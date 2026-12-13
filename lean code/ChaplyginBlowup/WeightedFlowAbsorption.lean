import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Absorb the separately weighted Faà di Bruno terms in the full
flow estimate. The small exponent of each individual term is retained
until after its low-order coefficient is estimated. -/

noncomputable section

open Finset

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 5300000 in
theorem flow_bound_of_mixed_derivative_terms {ι : Type*} (s : Finset ι)
    (B θ : ι → ℝ) {X D A R : ℝ}
    (hX : 0 ≤ X) (hD : 0 ≤ D) (hR : 0 ≤ R) (hA : 2*A ≤ R)
    (hθ : ∀ i ∈ s, 0 < θ i)
    (hCost : ∀ i ∈ s, 2*((s.card:ℝ)+1)*B i ≤ R^(θ i))
    (h : X ≤ A*D+∑ i ∈ s, B i*D^(θ i)*X^(1-θ i)) :
    X ≤ R*D := by
  by_cases hZero : D = 0
  · have hSum : (∑ i ∈ s, B i*D^(θ i)*X^(1-θ i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [hZero,Real.zero_rpow (hθ i hi).ne',mul_zero,zero_mul]
    rw [hZero,mul_zero]
    rw [hSum] at h
    simpa only [hZero,mul_zero,add_zero] using h
  by_contra! hLarge
  have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hZero)
  have hx : 0 < X := (mul_nonneg hR hD).trans_lt hLarge
  let K : ℝ := 2*((s.card:ℝ)+1)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hDiv : R < X/D := (lt_div_iff₀ hDp).2 hLarge
  have hFirst : A*D < X/2 := by
    have hm := (mul_le_mul_of_nonneg_right hA hD).trans_lt hLarge
    linarith only [hm]
  have hTerm (i : ι) (hi : i ∈ s) : B i*D^(θ i)*X^(1-θ i) ≤ X/K := by
    have hp : R^(θ i) ≤ (X/D)^(θ i) := Real.rpow_le_rpow hR hDiv.le (hθ i hi).le
    have hB : B i ≤ (X/D)^(θ i)/K :=
      (le_div_iff₀ hK).2 (by simpa only [K,mul_comm] using (hCost i hi).trans hp)
    calc
      _ ≤ ((X/D)^(θ i)/K)*D^(θ i)*X^(1-θ i) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hD _)) (Real.rpow_nonneg hX _)
      _ = (((X/D)^(θ i)*D^(θ i))*X^(1-θ i))/K := by ring
      _ = X/K := by
        rw [← Real.mul_rpow (div_nonneg hX hD) hD,div_mul_cancel₀ _ hZero,
          ← Real.rpow_add hx,show θ i+(1-θ i) = 1 by ring,Real.rpow_one]
  have hTail : (∑ i ∈ s, B i*D^(θ i)*X^(1-θ i)) ≤ X/2 := by
    refine (sum_le_sum hTerm).trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
    apply (div_le_div_iff₀ hK (by norm_num : (0:ℝ) < 2)).2
    dsimp only [K]
    nlinarith only [hX]
  linarith only [h,hFirst,hTail]

set_option maxHeartbeats 8000000 in
/-- Make the one-high-norm absorption with a linear exponent of the
low-order flow bound. The weight change appears to the first power. -/
theorem flow_bound_of_counted_partition_cost {ι : Type*} (s : Finset ι)
    (r : ℕ) (hr : 2 ≤ r) (B θ : ι → ℝ) (ℓ : ι → ℕ)
    {X D A E P J : ℝ} (hX : 0 ≤ X) (hD : 0 ≤ D)
    (hE : 1 ≤ E) (hP : 1 ≤ P) (hJ : 0 ≤ J)
    (hA : A ≤ E*J*P^3)
    (hℓ : ∀ i ∈ s, 2 ≤ ℓ i)
    (hθ : ∀ i ∈ s, ((ℓ i:ℝ)-1) ≤ ((r:ℝ)-1)*θ i)
    (hCost : ∀ i ∈ s, B i ≤ E*J^(θ i)*P^((ℓ i:ℝ)+θ i))
    (h : X ≤ A*D+∑ i ∈ s, B i*D^(θ i)*X^(1-θ i)) :
    X ≤ (2*((s.card:ℝ)+1)*E)^r*J*P^(2*r)*D := by
  let C : ℝ := 2*((s.card:ℝ)+1)*E
  let R := C^r*J*P^(2*r)
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hC : 2*E ≤ C := by
    dsimp only [C]
    have h : 0 ≤ (s.card:ℝ) := Nat.cast_nonneg _
    nlinarith only [mul_nonneg h hE₀]
  have hC₁ : 1 ≤ C := (by linarith : 1 ≤ 2*E).trans hC
  have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
  have hr' : (2:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hAR : 2*A ≤ R := by
    calc
      _ ≤ 2*(E*J*P^3) := mul_le_mul_of_nonneg_left hA (by norm_num)
      _ = (2*E*J)*P^3 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right
          (hC.trans (by simpa only [pow_one] using pow_le_pow_right₀ hC₁ (by omega : 1 ≤ r))) hJ)
        (pow_le_pow_right₀ hP (by omega)) (pow_nonneg hP₀ _) (mul_nonneg (pow_nonneg hC₀ _) hJ)
  have hθp (i : ι) (hi : i ∈ s) : 0 < θ i := by
    have hli : (2:ℝ) ≤ (ℓ i:ℝ) := by exact_mod_cast (hℓ i hi)
    have hpositive : 0 < ((r:ℝ)-1)*θ i := (by linarith : 0 < (ℓ i:ℝ)-1).trans_le (hθ i hi)
    exact pos_of_mul_pos_right hpositive (by linarith)
  refine flow_bound_of_mixed_derivative_terms s B θ hX hD hR hAR hθp ?_ h
  intro i hi
  have ht := (hθp i hi).le
  have hli : (2:ℝ) ≤ (ℓ i:ℝ) := by exact_mod_cast (hℓ i hi)
  have hT : 1 ≤ (r:ℝ)*θ i := by linarith only [hθ i hi,hli,ht]
  have hΘ : (ℓ i:ℝ)+θ i ≤ (2*(r:ℝ))*θ i := by
    linarith only [hθ i hi,hli,ht]
  have hJp : 0 ≤ J^(θ i) := Real.rpow_nonneg hJ _
  have hPp : 0 ≤ P^((ℓ i:ℝ)+θ i) := Real.rpow_nonneg hP₀ _
  calc
    _ ≤ 2*((s.card:ℝ)+1)*(E*J^(θ i)*P^((ℓ i:ℝ)+θ i)) :=
      mul_le_mul_of_nonneg_left (hCost i hi) (by positivity)
    _ = C*J^(θ i)*P^((ℓ i:ℝ)+θ i) := by dsimp only [C]; ring
    _ ≤ C^((r:ℝ)*θ i)*J^(θ i)*P^((2*(r:ℝ))*θ i) := mul_le_mul
      (mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC₁ hT) hJp)
      (Real.rpow_le_rpow_of_exponent_le hP hΘ) hPp (mul_nonneg (Real.rpow_nonneg hC₀ _) hJp)
    _ = R^(θ i) := by
      dsimp only [R]
      rw [Real.mul_rpow (mul_nonneg (pow_nonneg hC₀ _) hJ) (pow_nonneg hP₀ _),
        Real.mul_rpow (pow_nonneg hC₀ _) hJ,
        ← Real.rpow_natCast_mul hC₀,← Real.rpow_natCast_mul hP₀]
      push_cast; rfl

end ChaplyginBlowup.Acoustic
